import Erdos307.FactorFurther.All
import Erdos307.TailAudit.Family

namespace NewFactor.Further
open Erdos307 TailCertificate

theorem excludes {r : Row} (hr : r ∈ rows) {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 := by
  have hs : ∀ p ∈ r.base, p.Prime := by
    intro p h
    have hx : p ∈ P ∪ Q := hu ▸ Finset.mem_union_left _ h
    rcases Finset.mem_union.mp hx with hP | hQ
    · exact hp p hP
    · exact ht p hQ
  obtain ⟨hnd, hpv, hsum,hab⟩ := of_decide_eq_true (row_link hr)
  have hd : dprod r.base = r.d := by
    change (r.terms.toFinset.prod fun p => p) = r.d
    rw [List.prod_toFinset _ hnd]
    simpa using hpv
  have ha : csum r.base + 2*dprod r.base = r.a := by
    unfold csum
    rw [hd]
    change r.terms.toFinset.sum (fun p => r.d / p) + 2*r.d = r.a
    rw [List.sum_toFinset _ hnd]
    exact hsum
  apply excludes_family hs hd ha hab _ hq hf hp ht hu
  intro t
  rintro ⟨x,y,_,hx,hy⟩
  cases hside : r.plus with
  | true =>
    apply no_square hr t x
    simp only [Row.coeff,hside,if_true,pow_two]
    exact_mod_cast hx
  | false =>
    apply no_square hr t y
    simp only [Row.coeff,hside,Bool.false_eq_true,if_false,pow_two]
    exact_mod_cast hy

#print axioms excludes
end NewFactor.Further
