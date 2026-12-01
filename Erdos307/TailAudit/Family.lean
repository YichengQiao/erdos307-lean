import Erdos307.TailAudit.PrimeGrid
import Erdos307.Lvl60Factor

namespace TailCertificate
open Erdos307

theorem nat_tail_of_products {A B d a b q : Nat} (hA : A = B + 4*d)
    (hab : a*b = d*q) (hlt : a+b < A) (hs : (a+b)^2 = A*q+d) :
    NatTail A B d q := by
  have hsum : (a+b)^2 = B*q + 4*(a*b) + d := by
    rw [hs, hA, hab]
    ring
  refine ⟨a+b, if a ≤ b then b-a else a-b, hlt, by simpa [pow_two] using hs, ?_⟩
  by_cases h : a ≤ b
  · rw [if_pos h]
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left]
    nlinarith only [hsum]
  · rw [if_neg h]
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))
    simp only [Nat.add_sub_cancel_left]
    nlinarith only [hsum]

/-- Convert the recorded numerical certificate into an exclusion in the
original reciprocal-sum problem for the whole, unbounded family. -/
theorem excludes_family {S : Finset ℕ} {D A B : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hd : dprod S = D) (ha : csum S + 2*dprod S = A)
    (hAB : A = B + 4*D) (hc : ∀ q, ¬ NatTail A B D q)
    {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
    (hu : P ∪ Q = S ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ r ∈ Q, (r : ℚ)⁻¹) ≠ 1 := by
  intro heq
  have hp0 : (dprod P : ℚ) ≠ 0 := by exact_mod_cast (dprod_pos hP).ne'
  have hq0 : (dprod Q : ℚ) ≠ 0 := by exact_mod_cast (dprod_pos hQ).ne'
  rw [recipSum_eq P hP, recipSum_eq Q hQ] at heq
  obtain ⟨h1,h2⟩ := solution_structure (rigidity_coprime P hP) (rigidity_coprime Q hQ)
    (by exact_mod_cast hp0) (by exact_mod_cast hq0) heq
  obtain ⟨a,b,hab,_,hlt,hs⟩ := lvl60_factor_ab hS hq hqS (solution_disjoint hP hQ h2) hu h1 h2
  rw [ha] at hlt hs
  rw [hd] at hab hs
  exact hc q (nat_tail_of_products hAB hab hlt hs)

end TailCertificate

