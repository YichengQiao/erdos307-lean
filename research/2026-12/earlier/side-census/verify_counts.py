"""Check the published branch ledgers and the entry counts of their terminal tests."""
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

root = Path(__file__).resolve().parent


def primes(lo, hi):
    return [p for p in range(lo, hi + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def nine():
    cases = ((5, 29, 383, 13928814, 38666), (7, 11, 461, 535711592, 5242449),
             (11, 13, 317, 219878096, 1924028), (13, 17, 281, 113983494, 954211),
             (17, 0, 0, 32091469, 229682))
    for t, lo, hi, finite, big in cases:
        data = json.loads((root / f'nine-third-{t}.json').read_bytes())
        assert [row['fourth'] for row in data] == (primes(lo, hi) if lo else [None])
        for row in data:
            remainder = row['first_remainder']
            for previous, closed, remaining in row['alternates']:
                assert previous == remainder == closed + remaining
                remainder = remaining
            assert remainder == row['anchor_inputs']
            assert row['unclosed'] == [] and row['large'][2] == row['anchor_counts'][-1] == 0
        assert sum(r['finite'] for r in data) == finite
        assert sum(r['large'][0] for r in data) == big
        print('Nine; third prime', t, 'records', len(data), 'finite', finite, 'two large', big)


def twelve():
    lines = (root / 'twelve-totals.txt').read_text().splitlines()
    counts = {s[0]: list(map(int, s[1:])) for s in (l.split() for l in lines[1:-1])}
    assert len(counts) == 24
    assert list(map(int, lines[-1].split()[1:])) == [24] + [sum(r) for r in zip(*counts.values())]
    empty = sha256(b'').hexdigest()
    for sixth in (17, 19):
        plan = json.loads((root / f'twelve-sixth-{sixth}-plan.json').read_bytes())
        records = [json.loads(l) for l in (root / f'twelve-sixth-{sixth}.jsonl').read_bytes().splitlines()]
        assert [k for k, _ in records] == [r[0] for r in plan['shards']]
        assert len(set(k for k, _ in records)) == len(records)
        for (_, r), (_, n, m, *_digests) in zip(records, plan['shards']):
            assert r['finite']['rows'] == n and r['high']['rows'] == m
            assert r['finite']['open'] == r['anchor']['rows']
            for t in ('anchor', 'high'):
                assert r[t]['open'] == 0 and r[t]['openSha'] == empty
                assert (r[t]['totals'][-1] == 0 if r[t]['rows'] else r[t]['totals'] == [])
        totals = [sum(r['finite']['totals'][0] for _, r in records), plan['high'],
                  sum(r['high']['totals'][1] for _, r in records if r['high']['rows']),
                  sum(r['finite']['open'] for _, r in records),
                  sum(r['anchor']['totals'][1] for _, r in records if r['anchor']['rows'])]
        assert totals == counts[f'deep{sixth}']
        print('Twelve; sixth prime', sixth, 'records', len(records), 'totals', totals)
    print(lines[-1])


if __name__ == '__main__':
    nine()
    twelve()
