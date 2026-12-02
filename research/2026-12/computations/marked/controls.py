"""Small exact checks for the Euclidean divisor method and the polynomial verifier."""
from band_certificate import check_band
from residue_divisors import controls

if __name__ == '__main__':
    comparisons, positive = controls()
    assert (comparisons, positive) == (40941, 22105)
    print(f'{comparisons} direct divisor-list comparisons including {positive} positive residues.')
    # At k=14 the factor 1+2*k is 29 and divides 87. The centered polynomial 3*T
    # vanishes at that integer. Its remainder at -58 is -174, divisible by 87.
    cert = dict(lo=13, hi=15, m=1, mod=2, polys=[[0,3]], roots=[0])
    assert check_band(87, 2, 1, cert) == {29}
    print('Recovered the interior planted divisor 29 of 87.')

