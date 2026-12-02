import Next61Opp.TwoTail
import Erdos307.JacobiAlg

namespace Erdos307.Next61.TwoTail
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- No solution with 61 support primes contains every prime up to 277. No restriction on the
two other primes, their sizes, or their assignment to the sides is required. -/
theorem first59_excluded {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hcore : ((Finset.range 278).filter Nat.Prime) ⊆ P ∪ Q) : (P ∪ Q).card ≠ 61 := by
  let core := (Finset.range 278).filter Nat.Prime
  change core ⊆ P ∪ Q at hcore
  have card_core : core.card = 59 := by decide +kernel
  intro hc
  have htwo : ((P ∪ Q) \ core).card = 2 := by
    rw [Finset.card_sdiff_of_subset hcore, hc, card_core]
  obtain ⟨u,v,hne,hrest⟩ := Finset.card_eq_two.mp htwo
  have hu : u ∉ core := by
    have hh : u ∈ (P ∪ Q) \ core := by rw [hrest]; simp
    exact (mem_sdiff.mp hh).2
  have hv : v ∉ core := by
    have hh : v ∈ (P ∪ Q) \ core := by rw [hrest]; simp
    exact (mem_sdiff.mp hh).2
  have hU : P ∪ Q = (core ∪ {u}) ∪ {v} := by
    have he := Finset.sdiff_union_of_subset hcore
    rw [hrest] at he
    rw [← he]
    ext p
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have hh := (original_character hP hQ h hU (by decide +kernel) hu hv hne).1
  let d : ℕ := 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473106390
  let k : ℕ := 351066022283418386837215563960856353363132450605619755323727099205185594929612116316102731492123717712227819729143
  have hd : dprod core = d := by decide +kernel
  have hk : csum core+2*dprod core = k := by decide +kernel
  rw [hk, hd] at hh
  have hpos := hh (by decide +kernel)
  have hneg : jacobiSym (d:ℤ) k = -1 :=
    jacF_sound 272 _ _ _ (by decide +kernel) (by decide +kernel)
  rw [hneg] at hpos
  contradiction

end Erdos307.Next61.TwoTail

#print axioms Erdos307.Next61.TwoTail.first59_excluded
