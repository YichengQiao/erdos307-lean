import Erdos307.Level60Sectors
import Erdos307.Level61Bound

namespace PairBits.Global
open Erdos307 Finset
set_option maxRecDepth 8192

/-- Any 60-element prime support of mass at least two contains all 27 primes through 103. -/
theorem contains_small {U : Finset Nat} (hU : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    (hmass : 2 ≤ mass U) {p : Nat} (hp : p.Prime) (hb : p≤103) : p ∈ U := by
  by_contra hmiss
  have hpro : ∀ x ∈ insert p U,x.Prime := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · exact hU x hx
  have hh := recipSum_le_first_primes hpro
  rw [card_insert_of_notMem hmiss,hc,show 60+1=61 from rfl,sum_first61,sum_insert hmiss] at hh
  have ht : (N59:ℚ)/P59+(281:ℚ)⁻¹+(283:ℚ)⁻¹ < 2+(103:ℚ)⁻¹ := by
    unfold N59 P59
    norm_num
  have hinv := inv_cast_le hp.pos hb
  unfold mass at hmass
  linarith

/-- The larger of the remaining 59 primes is at least the 59th prime. -/
theorem runner_up_ge {U : Finset Nat} (hU : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    {m r : Nat} (hm : m ∈ U) (hrmax : ∀ p ∈ U.erase m,p≤r) : 277 ≤ r := by
  by_contra! hr
  let small := (Finset.range 277).filter Nat.Prime
  have hcard : small.card=58 := by decide
  have hh : U.erase m ⊆ small := by
    intro p hp
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (lt_of_le_of_lt (hrmax p hp) hr),hU p (mem_of_mem_erase hp)⟩
  have h := card_le_card hh
  rw [card_erase_of_mem hm,hc,hcard] at h
  omega

theorem cycle_forced_core {U : Finset Nat} (hU : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    (hcycle : IsCycle U) {m r : Nat} (hm : m ∈ U) (hrm : r < m)
    (hrmax : ∀ p ∈ U.erase m,p≤r) {p : Nat} (hp : p.Prime) (hb : p≤103) :
    p ∈ (U.erase m).erase r := by
  have hl := runner_up_ge hU hc hm hrmax
  have hmass : 2 ≤ mass U := by
    obtain ⟨P,Q,hd,hu,h₁,h₂⟩ := hcycle
    have hp' : ∀ x ∈ P,x.Prime := fun x hx => hU x (hu ▸ Finset.mem_union_left _ hx)
    have hq' : ∀ x ∈ Q,x.Prime := fun x hx => hU x (hu ▸ Finset.mem_union_right _ hx)
    have ha : (0:ℚ)<dprod P := by exact_mod_cast dprod_pos hp'
    have hb' : (0:ℚ)<dprod Q := by exact_mod_cast dprod_pos hq'
    rw [← hu,mass,Finset.sum_union hd,recipSum_eq P hp',recipSum_eq Q hq',h₁,h₂]
    exact recip_sum_ge_two (div_pos hb' ha) (by field_simp)
  exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,contains_small hU hc hmass hp hb⟩⟩

#print axioms cycle_forced_core
end PairBits.Global
