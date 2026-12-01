"""Compare the compiled Lean support registry with both text ledgers."""
import csv
import re
import subprocess
from pathlib import Path


def read_rows(path):
    with Path(path).open(encoding="utf8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def main():
    run = subprocess.run(["lake", "env", "lean", "Registry.lean"], check=True,
                         text=True, encoding="utf8", stdout=subprocess.PIPE)
    rows = read_rows("coverage.tsv")
    remaining = read_rows("remaining.tsv")
    entries = re.findall(r"^REG\t(\d+)\t([01]{4})\t([\d,]+)$", run.stdout, re.M)
    assert len(entries) == len(rows) == 3698
    seen = set()
    rest = []
    for i, (row, (num, flags, primes)) in enumerate(zip(rows, entries, strict=True), 1):
        assert int(row["upstream_id"]) == int(num) == i
        assert primes == row["all_59_primes"] and primes not in seen
        seen.add(primes)
        p = list(map(int, primes.split(",")))
        assert len(p) == len(set(p)) == 59 and p == sorted(p)
        earlier, formerly_open, new, open_now = map(int, flags)
        assert earlier + formerly_open == 1 and new + open_now == formerly_open
        assert open_now == int(row["certificate"] == "remaining")
        if open_now:
            rest.append(dict(upstream_id=num, all_59_primes=primes))
    assert rest == remaining
    print("3698 distinct supports matched all compiled membership flags;",
          len(rest), "remaining")


if __name__ == "__main__":
    main()
