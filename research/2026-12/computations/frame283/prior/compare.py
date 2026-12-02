"""Compare all residue counts for the two independent double-tail computations."""
import csv
from math import comb
from pathlib import Path


def rows(path):
    with path.open(encoding="ascii", newline="") as source:
        return list(csv.DictReader(source, delimiter="\t"))


def main():
    here = Path(__file__).resolve().parent
    primes = list(map(int, (here / "core.txt").read_text().split()))
    first = rows(here / "rows.tsv")
    second = rows(here / "independent.tsv")
    assert len(first) == len(second) == comb(len(primes), 2)
    pairs = set()
    represented = matched = 0
    for a, b in zip(first, second):
        i, j = int(a["i"]), int(a["j"])
        assert 0 <= i < j < len(primes) and (i, j) not in pairs
        pairs.add((i, j))
        assert (primes[i], primes[j]) == (int(a["p"]), int(a["q"]))
        assert all(a[col] == b[col] for col in ("i", "j", "p", "q"))
        assert int(a["orientations"]) == int(b["count"]) == 1 << i
        assert a["anchors"] == b["mod_matches"]
        assert int(a["all"]) == int(b["all_matches"]) == 0
        assert b["R_masks"] == ""
        represented += 1 << i
        matched += int(a["anchors"])
    assert len(primes) == 59 and represented + len(primes) + 1 == 2**59
    print(f"{len(pairs)} matching rows; {represented} orientations with at least two elements")
    print(f"{matched} pass both pivots; zero pass all their prime-square congruences")


if __name__ == "__main__":
    main()
