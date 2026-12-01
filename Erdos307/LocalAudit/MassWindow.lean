import Erdos307.LocalAudit.MassSplit

namespace TailCertificate.Local.MassSplit

private theorem one_round {s d p : Nat} (hp : 0 < p) (hd : 0 < d) (hdiv : p ∣ d) :
    d*(s/p) ≤ s*(d/p) ∧ s*(d/p) ≤ d*(s/p)+(d-1) := by
  have hprod := Nat.div_mul_cancel hdiv
  have hrem := Nat.div_add_mod s p
  have hm : 0 < d/p := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn] at hprod; simp_all
  have herr := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt s hp) hm
  have heq : s*(d/p) = d*(s/p)+(s%p)*(d/p) := calc
    s*(d/p) = (p*(s/p)+s%p)*(d/p) := by rw [hrem]
    _ = (d/p*p)*(s/p)+(s%p)*(d/p) := by ring
    _ = _ := by rw [hprod]
  rw [Nat.mul_comm p, hprod] at herr
  omega

/-- Summing downward-rounded reciprocal weights loses strictly fewer than e units. -/
theorem rounding_bounds {s d e : Nat} (H : Finset Nat) (hd : 0 < d) (he : 0 < e)
    (hc : H.card ≤ e) (hv : ∀ p ∈ H, 0 < p ∧ p ∣ d) :
    d*(∑ p ∈ H,s/p) ≤ s*(∑ p ∈ H,d/p) ∧ s*(∑ p ∈ H,d/p) < d*((∑ p ∈ H,s/p)+e) := by
  have h1 := Finset.sum_le_sum (s := H) (fun p hp => (one_round (s := s) (hv p hp).1 hd (hv p hp).2).1)
  have h2 := Finset.sum_le_sum (s := H) (fun p hp => (one_round (s := s) (hv p hp).1 hd (hv p hp).2).2)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h1 h2
  refine ⟨h1,?_⟩
  have hupper : s*(∑ p ∈ H,d/p) ≤ d*(∑ p ∈ H,s/p) + H.card*(d-1) := by simpa using h2
  have h3 := Nat.mul_le_mul_right (d-1) hc
  have heq : d-1+1=d := by omega
  have h4 : e*(d-1)+e=e*d := calc
    _ = e*(d-1+1) := by ring
    _ = _ := by rw [heq]
  rw [Nat.mul_add,Nat.mul_comm d e]
  exact hupper.trans_lt (Nat.add_lt_add_left (lt_of_le_of_lt h3 (by omega)) _)

private theorem prod_monotone {n x y : Nat} (hxy : x ≤ y) (hy : 2*y ≤ n) :
    x*(n-x) ≤ y*(n-y) := by
  have hx' : x ≤ n := by omega
  have hy' : y ≤ n := by omega
  zify [hx',hy'] at hxy hy ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show (0:Int) ≤ n-y-x by omega)]

/-- Certificates at the two endpoints enclose every quantized mass of the smaller side.
The integer e is the maximum number of downward roundings. -/
theorem quantized_band {d n s t x w e l h : Nat}
    (hs : 0 < s) (hx : 2*x ≤ n)
    (hwlo : d*w ≤ s*x) (hwhi : s*x < d*(w+e))
    (hsmall : t*d^2 ≤ t*(x*(n-x))+d^2) (hupper : x*(n-x) < d^2)
    (hhalf : 2*(d*(l+e-1)) ≤ s*n)
    (hlcert : t*(d*(l+e-1))*(s*n-d*(l+e-1))+(s*d)^2 ≤ t*(s*d)^2)
    (hrcert : (s*d)^2 ≤ (d*(h+1))*(s*n-d*(h+1))) (ht : 0 < t) : l ≤ w ∧ w ≤ h := by
  have hscale : s*n-s*x = s*(n-x) := (Nat.mul_sub _ _ _).symm
  have hxhalf : 2*(s*x) ≤ s*n := by nlinarith only [Nat.mul_le_mul_left s hx]
  constructor
  · by_contra! hl
    have hwe : w+e ≤ l+e-1 := by omega
    have hy := lt_of_lt_of_le hwhi (Nat.mul_le_mul_left d hwe)
    let u := s*x
    let v := d*(l+e-1)
    have huv : u < v := hy
    have hvn : v ≤ s*n := by change 2*v ≤ s*n at hhalf; omega
    have hun : u ≤ s*n := huv.le.trans hvn
    have hp : u*(s*n-u) < v*(s*n-v) := by
      change 2*v ≤ s*n at hhalf
      zify [hun,hvn] at huv hhalf ⊢
      nlinarith only [mul_pos (sub_pos.mpr huv) (show (0:Int) < (s:Int)*n-v-u by omega)]
    change s*x*(s*n-s*x) < d*(l+e-1)*(s*n-d*(l+e-1)) at hp
    rw [hscale] at hp
    have h₁ := Nat.mul_lt_mul_of_pos_left hp ht
    have h₂ := Nat.mul_le_mul_left (s^2) hsmall
    nlinarith only [h₁,h₂,hlcert]
  · by_contra! hh
    have hbase : d*(h+1) ≤ s*x := (Nat.mul_le_mul_left d hh).trans hwlo
    have hmono := prod_monotone hbase hxhalf
    rw [hscale] at hmono
    have h₁ := Nat.mul_lt_mul_of_pos_left hupper (Nat.pow_pos hs (n:=2))
    nlinarith only [hmono,h₁,hrcert]

#print axioms rounding_bounds
#print axioms quantized_band
end TailCertificate.Local.MassSplit
