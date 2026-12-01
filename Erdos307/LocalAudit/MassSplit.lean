import Erdos307.LocalAudit.Family

namespace TailCertificate.Local.MassSplit
open Erdos307

/-- Either orientation of a partition yields the same residual. -/
theorem mass_identity {α β a b q : Nat} (hb : b = q*α) (ha : β = q*a+α) :
    (α*β)^2 = (β*a)*(α*b) + α^2*(α*β) := by
  rw [hb,ha]
  ring

/-- The rational upper-root test in division-free integer form. -/
theorem upper_polynomial {α β a b q t : Nat} (hb : b = q*α) (ha : β = q*a+α)
    (hlarge : β ≤ t*α) (ht : t ≤ q) :
    (α*β)*(q^2+t^2) ≤ (t*(β*a+α*b)+α*β)*q := by
  have h2 : t*β ≤ q^2*α := calc
    t*β ≤ t*(t*α) := Nat.mul_le_mul_left _ hlarge
    _ = t^2*α := by ring
    _ ≤ q^2*α := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
  have hi : (α*β)*(q^2+t^2) ≤ t*(β^2+q^2*α^2) := by
    zify at h2 hlarge ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlarge) (sub_nonneg.mpr h2)]
  have he : q*(β*a+α*b)+α*β = β^2+q^2*α^2 := by rw [ha,hb]; ring
  rw [←he] at hi
  have := Nat.mul_le_mul_right (α*β) ht
  nlinarith only [hi,this]

/-- A certificate at the single integer k bounds every possible q in the large branch. -/
theorem below_cut {D N t k q : Nat} (ht : t ≤ k) (hs : t*N+D ≤ 2*D*k)
    (hc : (t*N+D)*k < D*(k^2+t^2))
    (hp : t ≤ q → D*(q^2+t^2) ≤ (t*N+D)*q) : q < k := by
  by_contra! hq
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hq
  have hpoly := hp (ht.trans hq)
  rw [he] at hpoly
  have := Nat.mul_le_mul_right e hs
  nlinarith only [hpoly,hc,this,Nat.zero_le (D*e^2)]

/-- A solution either gives a small exact partition residual or puts q below k. -/
theorem solution_split {S P Q : Finset Nat} {q t k : Nat} (hq : q.Prime) (hfree : q ∉ S)
    (hP : ∀ p ∈ P,p.Prime) (hQ : ∀ p ∈ Q,p.Prime) (hU : P ∪ Q = S ∪ {q})
    (he : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) = 1)
    (ht : t ≤ k) (hs : t*csum S+dprod S ≤ 2*dprod S*k)
    (hc : (t*csum S+dprod S)*k < dprod S*(k^2+t^2)) :
    q < k ∨ ∃ A C : Finset Nat, Disjoint A C ∧ A ∪ C = S ∧
      t*dprod A^2 ≤ dprod S ∧
      dprod S^2 = (dprod C*csum A)*(dprod A*csum C) + dprod A^2*dprod S := by
  obtain ⟨A,C,hd,hu,_,_,hb,ha⟩ := crossed_partition_of_solution hq hfree hP hQ hU he
  have hD : dprod S = dprod A*dprod C := hu ▸ dprod_union_disjoint hd
  have hN : csum S = dprod C*csum A+dprod A*csum C := by
    rw [←hu,csum_union_eq hd]
  by_cases h : t*dprod A^2 ≤ dprod S
  · exact Or.inr ⟨A,C,hd,hu,h,by rw [hD]; exact mass_identity hb ha⟩
  · left
    have hlarge : dprod C ≤ t*dprod A := by
      rw [hD] at h
      apply le_of_lt
      apply Nat.lt_of_mul_lt_mul_left (a := dprod A)
      nlinarith only [Nat.lt_of_not_ge h]
    apply below_cut ht hs hc
    intro htq
    rw [hD,hN]
    exact upper_polynomial hb ha hlarge htq

#print axioms solution_split
end TailCertificate.Local.MassSplit
