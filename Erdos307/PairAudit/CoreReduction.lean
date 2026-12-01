import Erdos307.PairAudit.CoreCover
import Erdos307.PairAudit.XorFold

namespace PairBits.CoreSearch
open Erdos307 Finset PairBits.Dictionary
set_option maxRecDepth 4096

def tagOf (heads : List Nat) (p : Nat) := code heads (fun a => negative a p)

theorem fold_tag (heads xs : List Nat) (start : Nat) :
    xs.foldl (fun k p => k ^^^ tagOf heads p) start = start ^^^ combined heads xs := by
  induction xs generalizing start with
  | nil => simp [combined]
  | cons p xs ih =>
    change xs.foldl _ (start ^^^ tagOf heads p) = start ^^^ (tagOf heads p ^^^ combined heads xs)
    rw [ih,Nat.xor_assoc]

def run (tag : Nat → Nat) (test : Leaf) :=
  walk tag test options 31 (isum forcedSmall) (forcedSmall.foldl (fun k p => k ^^^ tag p) 0) forcedSmall.reverse

theorem mass_of_cycle {U : Finset Nat} (hU : ∀ p ∈ U,p.Prime) (h : IsCycle U) : 2 ≤ mass U := by
  obtain ⟨P,Q,hd,hu,h₁,h₂⟩ := h
  have hp : ∀ x ∈ P,x.Prime := fun x hx => hU x (hu ▸ Finset.mem_union_left _ hx)
  have hq : ∀ x ∈ Q,x.Prime := fun x hx => hU x (hu ▸ Finset.mem_union_right _ hx)
  have a : (0:ℚ)<dprod P := by exact_mod_cast dprod_pos hp
  have b : (0:ℚ)<dprod Q := by exact_mod_cast dprod_pos hq
  rw [←hu,mass,Finset.sum_union hd,recipSum_eq P hp,recipSum_eq Q hq,h₁,h₂]
  exact recip_sum_ge_two (div_pos b a) (by field_simp)

/-- An actual cycle in the subcritical sector must reach the checker with the
precise core, XOR and weight. The range of the largest prime is unrestricted. -/
theorem run_complete {U : Finset Nat} (hp : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    (cy : IsCycle U) {m r : Nat} (hm : m ∈ U) (hr : r ∈ U.erase m)
    (hrm : r < m) (hrmax : ∀ p ∈ U.erase m, p ≤ r) (hs : mass (U.erase m) < 2)
    (heads : List Nat) (hh : ∀ p ∈ heads,p ∈ U.erase m ∧ p≠2)
    (check : Leaf) (hcheck : run (tagOf heads) check = true) :
    ∃ core rest : List Nat, core.Pairwise (· < ·) ∧ core.toFinset=(U.erase m).erase r ∧
      r ∈ rest ∧ check (weight core.toFinset) (tagOf heads r ^^^ tagOf heads m) core.reverse rest = true := by
  have h2 := mass_of_cycle hp cy
  obtain ⟨v,hv,hlen,hpair,heq,hweight⟩ := actual_core hp hc cy h2 hm hr hrm hrmax
  have hbounds := leaf_bounds hp hc h2 hm hr hrm hs
  dsimp only at hbounds
  obtain ⟨_,hbound,_,_⟩ := hbounds
  rw [hweight] at hbound
  have hcut : 2*unit < isum forcedSmall+isum v+2*atom r+60 := by omega
  unfold run at hcheck
  obtain ⟨rest,hrest,hit⟩ := walk_sound (tagOf heads) check options options_sorted
    (fun _ h => options_pos h) 31 (isum forcedSmall)
    (forcedSmall.foldl (fun k p => k ^^^ tagOf heads p) 0) forcedSmall.reverse v r hv hlen hcut hcheck
  have hnot : r ∉ forcedSmall++v := by
    intro h
    have h' := List.mem_toFinset.mpr h
    rw [heq] at h'
    exact (Finset.mem_erase.mp h').1 rfl
  have hset : (r::(forcedSmall++v)).toFinset=U.erase m := by
    simp only [List.toFinset_cons,heq,Finset.insert_erase hr]
  have hsig := cycle_core_xor hp cy hm (List.nodup_cons.mpr ⟨hnot,hpair.nodup⟩) hset hh
  have he : (forcedSmall++v).foldl (fun k p => k ^^^ tagOf heads p) 0 =
      tagOf heads r ^^^ tagOf heads m := by
        rw [fold_tag,Nat.zero_xor]
        exact hsig
  rw [List.foldl_append] at he
  refine ⟨forcedSmall++v,rest,hpair,heq,hrest,?_⟩
  simpa only [heq,hweight,List.reverse_append,he] using hit

#print axioms run_complete
end PairBits.CoreSearch
