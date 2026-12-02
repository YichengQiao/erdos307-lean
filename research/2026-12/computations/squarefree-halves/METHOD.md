# Two complementary squarefree factors in a three-prime construction

For a squarefree positive integer W write N(W)=sum(W/p : p prime, p|W), including N(1)=0. Arithmetic differentiation and its connection with mutually reciprocal prime sums go back to Ufnarovski and Åhlander, *How to Differentiate a Number* (JIS 6, 2003), and Kovič, *The arithmetic derivative and antiderivative* (JIS 15, 2012). We make no general priority claim.

Choose an odd prime q and an odd positive m. Set b=q+2, Y=b m²−2, U=bm−2 and V=bm+2. A candidate left set is {2,q,Y}; require Y prime and distinct from q, hence m≥3. Direct expansion gives N(P)=UV and b D(P)=2qUV−4q². The odd numbers U,V are coprime. Hence the original equation is equivalent to U,V squarefree and the following two scalar equations for their actual prime-factor derivative values. The unique right side consists of all prime divisors of UV. Freshness follows also from gcd(D(P),N(P))=1.

| Branch | N(U) | N(V) | additional restriction |
| --- | --- | --- | --- |
| regular | q(m−1) | q(m+1) | |
| biased | (2q+2)m−q−2 | q−2−2m | q>2m+2 |

To prove completeness start with V N(U)+U N(V)=2qY. Multiplying by b, reducing modulo U and V, and cancelling 4 gives integer k=(bN(U)+q²)/U and l=(bN(V)−q²)/V. Using V−U=4 gives k+l=2q. Modulo b, k,l both equal −2 since U,V are respectively −2,2 and b is odd. Since k>0 and V>q gives l>−q, the only pairs are (q,q),(2q+2,−2). Solving gives the table. Multiplication verifies each converse with positive denominators. The Lean source contains a separate formal sufficiency proof. The rank and divisor calculations below are external.

## A reciprocity restriction on each block

Take s=1 for W=U and s=−1 for W=V. Both branches give

    lambda W − m N(W) = 2(m−s)².

In the regular branch lambda=m−s. In the biased branch lambda=2m−1 for U and 1 for V. The number W is odd and gcd(W,m)=1. Also gcd(W,m−s)=1: a common prime would divide q because W≡qs mod(m−s); then q|Y, impossible for the distinct left primes. At every prime p|W the Legendre symbol (W/p | p) is therefore (−2m | p). On multiplying all such identities, each unordered pair of prime divisors contributes one reciprocity sign. This yields

    J(−2m,W) = (−1)^B,     B=binomial(h,2), h=#{p|W : p≡3 mod4}.

Put n=omega(W), H=sum((p−1)/2 : p|W). Then W≡1+2H+4B mod8, and N(W)/W≡sum p≡n+2H mod8. Therefore m(n+2H)≡lambda mod8. To evaluate the Jacobi symbol use W≡−2s mod m. Write e4(t)=(t−1)/2 mod2 and e2(t)=(t²−1)/8 mod2 for odd t. The exponent of the left sign, plus B, is

    e4(W)+e2(W)+e2(m)+e4(m)e4(W)+[s=1]e4(m)+B.

It must be even. The 512 residues for (n,H,B,m) for each choice are checked in rank_law.py. This gives regular (nU,nV) in {0,6}×{0,2} modulo 8; biased ranks are both 1 or 7 modulo 8. The independent mixed partner law for a solution with P={2,q,Y} requires nU+nV≡q+Y≡2q mod8. Consequently for q=1 mod4 the two possible rank pairs are (0,2) regular and (1,1) biased. For q=3 mod4 they are (6,0) regular and (7,7) biased.

In the biased branch V cannot be prime: N(V)=1 would force q=2m+3 and V=(2m+1)(m+2). Thus V has at least seven distinct prime factors (at least nine if q=1 mod4). Since N(V)/V<1/m, AM–GM gives V>(n m)^n for n=omega(V). This covers every height. For direct small-data validation, triple.py exhausts smallest to largest prime triples a<b<c. Here V−mN(V)=2(m+1)², m<a≤3m; if a≥3m+1 then abc−m(ab+bc+ca)≥a²(a−3m)>2(m+1)². The norm is ((a−m)b−ma)((a−m)c−ma)=(ma)²+2(a−m)(m+1)², with both factors positive. All m=3,5,...,8001 produced zero such prime triples.

## Arbitrary-height inverse test

Fix the whole factor set of one block except for one fresh prime x, with prescribed factors F, D=product(F), N=sum(D/p). Writing its factor product as Dx and its derivative as Nx+D makes every row a single equation (Aq+B)x=sg q²+Dq+2D. In the order regular U, regular V, biased U, biased V, the sign sg is +,−,+,−, and (A,B) is respectively (D−N,−2N), (D−N,−2N), (2D−N,2D−2N), (−N,−2(D+N)). Let g=gcd(A,B), a=A/g,b=B/g. Every signed j=aq+b divides the integer R=sg b²−Dba+2Da². Our rows verify R≠0 and a≠0, so j=0 is also excluded. Since gcd(R,a)=1, lift the residue j≡b mod |a| to a positive modulus K|a| with (K|a|)³>|R| and gcd(K,R)=1. PARI divisorslenstra enumerates every positive divisor in each positive or negative class. The ledger contains 246 different F, 197 with at least 61 marked true primes, up to 302; all 984 cases, 8742 lifted classes, and 12 signed divisors yielded no positive odd q,x,m. The opposite block is unrestricted. This covers those listed cores only. small.py checks 3,850,755 small prime sets for the regular branch independently.

## Exact controls and open seed

controls.py solves the original linear equation for all nonnegative candidate numerator pairs in 1,936 test pairs (q,m); it finds precisely the 1,936 regular and 932 biased predictions, checking every reciprocal product with Fraction. All-positive planted examples include (q,m,nU,nV)=(3,3,6,12) and (23,3,119,15). The numerators in those coefficient examples are deliberately supplied.

first_control.py gives 3+63 actual primes, proving the two cross products of the first equality identical. The extra right primes are 16087 and a 129-digit prime V, and the new left prime Y has 256 digits; PARI isprime proves all three. The second equality fails, with its exact signed defect D(P)−N(Q) in positive-first.json. Its reciprocal product is about 0.821714. This is a first-cross control only.

mass_seed.py constructs a positive parameter congruence class placing 103 and 105 genuine prime factors in U,V respectively. Their masses are just below 3/5 and the total already fixed with 2,3 exceeds 2.0333. For s=±1 choose m≡s(2/b−p q²/b²) mod p² for p in its block. This gives v_p(UV)=1 and UV/p≡2qY mod p at every marked prime simultaneously. The class also satisfies m≡3 mod6. mass_candidate.py tests indices 0..29999 against all other primes up to 99991 and locates a 2221-digit probable prime Y at index 41. Positive-first.json and this large partial construction are distinct examples. Independent verification of the ECPP certificate proves this value prime. The latter has two unknown residuals; their full squarefreeness and actual derivative values have not been determined. Consequently an original second defect and a complete right prime table have not been obtained for the large seed.

From the exact reciprocal mass still missing in each block, each further prime must be at least 95034793010690 and 426963010716 respectively. Both residuals (836 and 832 digits) have no prime divisor up to 5000000. This leaves an interval of possible further prime factors and gives no full exclusion by size. check_candidate.py reproduces the bounds.

