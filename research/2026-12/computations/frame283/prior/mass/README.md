# A finite interval for the smaller tail on the 283 core

Let \(S=\{p:p\le271,\ p\text{ prime}\}\cup\{283\}\), and write the extra primes \(u<v\). The two placements on the same side were excluded by the two independent enumerations in the parent directory. The opposite-side computations here imply \(u<10^{11}\). The independent fixed-tail computations in [the single-tail audit](../../README.md) imply \(u>1000\) and \(v>1000\).

Let \(h=\sum_{p\in S}1/p\). Partition \(S\) into two sets with masses \(r,h-r\), with 2 in the first set. If \(u,v\ge L\) give an opposite-side solution then
\[
 0<1-r(h-r)\le h/L+1/L^2.
\]
Thus \((2r-h)^2\) lies in \([h^2-4,h^2-4+4h/L+4/L^2]\). For each sign of \(2r-h\) use integer square roots on exact rational numbers and outward rounding. Scaling by \(2^{60}\) and flooring each individual reciprocal shifts the subset sum downward by less than 59 units. The generator accounts for all 59 units and writes two closed integer intervals.

The 58 variable primes are divided cyclically into four groups. Every pair of group subsets has one label, including when weights coincide. For each closed interval the enumerator matches one pair of group sums against the other, using disjoint intervals on the first pair sum. Because 2 fixes the orientation, the represented domain is all \(2^{58}\) unordered partitions of \(S\). On each matching mask, set \(a=D(R), A=C(R), b=D(T), B=C(T)\). The only possible ordered tails are
\[
 u_R=(b^2+aB)/(ab-AB),\qquad v_T=(a^2+bA)/(ab-AB).
\]
Testing positivity, both size bounds and both exact divisions covers every genuine pair with smaller tail at least \(L\).

| \(L\) | Masks in the windows | Positive denominator | Both quotients at least \(L\) | Both integral |
|---:|---:|---:|---:|---:|
| \(10^{14}\) | 130,629 | 130,609 | 66,724 | 0 |
| \(10^{12}\) | 13,089,298 | 13,089,278 | 6,691,121 | 0 |
| \(10^{11}\) | 130,878,575 | 130,878,555 | 66,899,277 | 0 |

The result is an external exact-integer computation. The small-instance oracle compares the complete matching masks and the integer frames with a direct enumeration. A separate endpoint audit checks outward rounding and 298 planted rational frames. The table has no guessed upper bound on either input prime. For the remaining smaller prime \(u\), remove \(v\) from its side. Write \(a_0,A_0\) for the product and numerator on the side without \(v\) yet, and \(b_0,B_0\) for the opposite side. The equation gives
\[
 v(a_0 b_0-A_0 B_0)=a_0 B_0,\qquad
 v\le a_0B_0\le C(S\cup\{u\})=C(S)u+D(S).
\]
Both bounds are finite, but the central range of smaller tails is still open.

In Linux, run from this directory with Python 3, GMP and a C++20 compiler with OpenMP support. The script also accepts a threshold and a label.

~~~sh
bash check.sh 100000000000 11
~~~

The raw per-band rows are in the corresponding `bands11.tsv` file, with the result in `result11.log`. 