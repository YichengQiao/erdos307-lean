"""Exact arithmetic shared by the marked-core verifiers."""
from math import gcd, prod
from pathlib import Path
import json
import os
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent

def coefficients(primes):
    denominator = prod(primes)
    return denominator, sum(denominator // p for p in primes)

def jacobi(a, n):
    assert n > 0 and n % 2
    sign = 1
    a %= n
    while a:
        while not a % 2:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0

def certify_peeled_primes(required):
    """Lucas criterion using the supplied complete factorization of each p-1."""
    rows = json.loads((ROOT / "data/factor-primality.json").read_bytes())
    known = {2}
    for p in sorted(map(int, rows)):
        if p == 2:
            continue
        factors = rows[str(p)]
        assert len(factors) == len({q for q, _, _ in factors})
        assert all(q in known and e >= 1 for q, e, _ in factors)
        assert prod(q**e for q, e, _ in factors) == p - 1
        for q, _, g in factors:
            assert pow(g, p-1, p) == 1
            assert gcd(pow(g, (p-1)//q, p)-1, p) == 1
        known.add(p)
    assert set(required) <= known

def pari(command):
    binary = os.getenv("GP") or shutil.which("gp")
    if binary is None:
        raise SystemExit("Install PARI/GP and put gp on PATH (or set GP).")
    job = subprocess.run([binary, "-q", "-f", "-s", "192M"], input=command+"\nquit\n",
                         text=True, capture_output=True, check=True)
    if job.stderr.strip():
        raise RuntimeError(job.stderr.strip())
    return job.stdout.strip().splitlines()

