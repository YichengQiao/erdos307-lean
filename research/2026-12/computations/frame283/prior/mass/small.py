"""Compare every labeled subset and every exact integer frame on small cores."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from fractions import Fraction
from itertools import combinations
from math import prod
from windows import bounds

SCALE=1<<60


def main(binary):
    controls=0
    for n in (8,13,18):
        ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61][:n]
        masses=[SCALE//2]
        for p in ps[1:]:
            masses += [x+SCALE//p for x in masses]
        points=sorted(masses)
        windows=[(points[len(points)//7],points[len(points)//6]),
                 (points[len(points)//2],points[len(points)//2]+3)]
        expected={2*i+1 for i,mass in enumerate(masses) if any(a<=mass<=b for a,b in windows)}
        with tempfile.TemporaryDirectory() as path:
            p=Path(path)
            (p/"core").write_text(" ".join(map(str,ps)))
            (p/"windows").write_text("".join(f"{a} {b}\n" for a,b in windows))
            totals=[0]*4
            integral=set()
            for mask in expected:
                left=[q for i,q in enumerate(ps) if mask>>i&1]
                right=[q for i,q in enumerate(ps) if not mask>>i&1]
                a,b=prod(left),prod(right)
                A,B=sum(a//q for q in left),sum(b//q for q in right)
                h=a*b-A*B
                totals[0]+=1
                if h<=0: continue
                totals[1]+=1
                u,v=Fraction(b*b+a*B,h),Fraction(a*a+b*A,h)
                if min(u,v)<5:continue
                totals[2]+=1
                if u.denominator==v.denominator==1:
                    integral.add(mask)
                    totals[3]+=1
            for threshold in (0,5):
                subprocess.run([binary,str(p/"core"),str(p/"windows"),str(threshold),"54","47",str(p/"counts"),str(p/"hits")],
                    env={**os.environ,"OMP_NUM_THREADS":"3"},check=True,stdout=subprocess.DEVNULL)
                hits={int(s) for s in (p/"hits").read_text().splitlines()[1:]}
                assert hits==(expected if threshold==0 else integral)
                with (p/"counts").open() as f:
                    rows=list(csv.DictReader(f,delimiter="\t"))
                cols=["mass","positive","large","integral"]
                assert [sum(int(r[col]) for r in rows) for col in cols]==(totals if threshold else [len(expected),0,0,0])
                controls+=1
        print("core",n,"all fixed-2 assignments",len(masses),"matching masks",len(expected),"direct frame counts",totals,flush=True)
    # Use small artificial denominators with total mass above two so the bound
    # can also be checked exhaustively on both sides of its two roots.
    checked=0
    for ps in ([2,2,3,3,4,5,7],[2,2,2,3,3,4,5,7]):
        h=sum((Fraction(1,q) for q in ps),Fraction())
        for threshold in (3,17,71,251):
            ranges=bounds(ps,threshold,SCALE)
            for size in range(len(ps)+1):
                for split in combinations(ps,size):
                    s=sum((Fraction(1,q) for q in split),Fraction())
                    if s*(h-s)<1<=(s+Fraction(1,threshold))*(h-s+Fraction(1,threshold)):
                        m=sum(SCALE//q for q in split)
                        assert any(a<=m<=b for a,b in ranges)
                        checked+=1
    print("independent positive window checks",checked,"binary comparisons",controls)


if __name__=="__main__":
    main(sys.argv[1])
