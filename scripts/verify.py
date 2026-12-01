"""Check the public proof sources against the manifest and independent build records."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parents[1]
VERIFICATION = ROOT / "verification"
SIDE_MODULES = {"Erdos307/Side61.lean", "Erdos307/ThreeSide.lean"}
DIGEST = re.compile(r"[a-f0-9]{64}")


def file_digest(path):
    hasher = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            hasher.update(chunk)
    return hasher.hexdigest()


def check_sources():
    manifest = {}
    lines = (VERIFICATION / "proof-sources.sha256").read_text(encoding="utf8").splitlines()
    for line in lines:
        expected_hash, name = line.split("  ", 1)
        if name in manifest or not DIGEST.fullmatch(expected_hash):
            raise ValueError(f"Invalid source manifest entry: {name}")
        if file_digest(ROOT / name) != expected_hash:
            raise ValueError(f"Source hash mismatch: {name}")
        manifest[name] = expected_hash

    library = ROOT / "Erdos307"
    actual_library = {path.relative_to(ROOT).as_posix() for path in library.rglob("*.lean")}
    recorded_library = {name for name in manifest if name.startswith("Erdos307/")}
    if actual_library != recorded_library:
        raise ValueError("Unexpected or missing library source")
    return manifest, recorded_library


def check_cold_build(manifest, library, build):
    seen = set()
    with (VERIFICATION / "cold-modules.tsv").open(encoding="utf8", newline="") as stream:
        for record in csv.DictReader(stream, delimiter="\t"):
            module = record["module"]
            name = module.replace(".", "/") + ".lean"
            if name in seen:
                raise ValueError(f"Duplicate cold build entry: {module}")
            if record["source_sha256"] != manifest.get(name):
                raise ValueError(f"Cold source hash mismatch: {module}")
            if not DIGEST.fullmatch(record["object_sha256"]):
                raise ValueError(f"Invalid compiled-object hash: {module}")
            seen.add(name)

    required_main_modules = (library - SIDE_MODULES) | {"JSP307.lean"}
    if seen != required_main_modules or len(seen) != build["module_count_including_root"]:
        raise ValueError("Incomplete main-proof inventory")
    for name in SIDE_MODULES:
        if manifest[name] != build["supplemental_sides"][name]["source_sha256"]:
            raise ValueError(f"Supplemental source hash mismatch: {name}")
    return len(seen)


def check_axiom_reports():
    names = []
    for name in ["Audit.lean", "SideAudit.lean"]:
        source = (ROOT / name).read_text(encoding="utf8")
        names.extend(re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE))
    expected = [
        f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for name in names
    ]
    saved = (VERIFICATION / "axioms.txt").read_text(encoding="utf8").splitlines()
    if saved != expected:
        raise ValueError("Saved axiom reports differ from the audit requests")
    return len(saved)


def check_archive(path, archive_hash, names, prefix, manifest):
    if file_digest(path) != archive_hash:
        raise ValueError(f"Wrong archive: {path}")
    with ZipFile(path) as archive:
        for name in names:
            data = archive.read(prefix + name)
            if sha256(data).hexdigest() != manifest[name]:
                raise ValueError(f"Archive member differs: {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-archive", type=Path, help="also compare the pinned main-release ZIP")
    parser.add_argument("--supplement-archive", type=Path, help="also compare the two supplemental source files")
    args = parser.parse_args()

    manifest, library = check_sources()
    build = json.loads((VERIFICATION / "build.json").read_text(encoding="utf8"))
    cold_count = check_cold_build(manifest, library, build)
    axiom_count = check_axiom_reports()
    if args.base_archive:
        check_archive(args.base_archive, build["base_source_archive_sha256"],
                      set(manifest) - SIDE_MODULES, "", manifest)
    if args.supplement_archive:
        check_archive(args.supplement_archive, build["supplement_archive_sha256"],
                      SIDE_MODULES, "overlay/", manifest)
    print(f"{len(manifest)} source and data digests; {cold_count} main-proof modules; "
          f"{len(SIDE_MODULES)} side modules; {axiom_count} saved axiom reports")


if __name__ == "__main__":
    main()
