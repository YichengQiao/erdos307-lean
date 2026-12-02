"""A second proof specifically exploiting distinct odd prime tails and the <3/5 base masses."""
from paired import data,here,changes
from fractions import Fraction as F
from collections import Counter
import json
S,T=json.loads((here/'blocks.json').read_bytes())
assert all(F(a,d)<F(3,5) for d,a in map(data,[S,T]))
# For m odd, y prime distinct from q forces m>=3 and y>=9q+16>9q.
# q>=17 would imply total product strictly below 1.
upper=(F(1,2)+F(10,9*17))*(F(6,5)+F(1,3)+F(1,5))
assert upper<1
print('q>=17 product strictly below',upper,'using two distinct odd new primes')
for block in [S,T]:
    print('base size',len(block))
    for side in [-1,1]:
        counts=Counter();hits=[]
        for omit,ss in changes(block):
            d,a=data(ss)
            for q in (3,5,7,11,13):
                if q in ss:counts['q present']+=1;continue
                den=q*d-(q+2)*a
                # sign -1 denotes U here: (q+2)d+q²; V has (q+2)d−q².
                num=(q+2)*d-side*q*q
                assert den>0 and num>0
                new,rem=divmod(num,den)
                if rem:
                    counts['nonintegral']+=1;continue
                counts['integral']+=1;hits.append((omit,q,new))
        print('U' if side==-1 else 'V',dict(counts),'integer single-block tails',hits)
        assert not hits
for block in [S,T]:
    d,a=data(block);assert F(a,d)+F(1,3)<1
print('biased branch: U mass must exceed 1 for m>1, while all these U masses remain below 14/15')

