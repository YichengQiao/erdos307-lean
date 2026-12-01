import Erdos307.PairAudit.CoreReduction

namespace PairBits.CoreSearch
open Erdos307 Finset PairBits.Dictionary

def extraHeads : List Nat := [107,109,113]

/-- After the cheap weight tests, only a few collisions need the extra
character equations. Include an extra head only when the core contains it. -/
def rejectPair (cur : Nat) (revCore rest : List Nat) (r m : Nat) : Bool :=
  if r ∉ rest ∨ 2*unit ≤ cur+atom r ∨ cur+atom r+atom m+60 ≤ 2*unit then true else
    extraHeads.any (fun p => decide (p ∈ revCore ∧
      combined [p] revCore ≠ (tagOf [p] r ^^^ tagOf [p] m)))

theorem genuine_pair_survives {U : Finset Nat} (hp : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    (cy : IsCycle U) {m r : Nat} (hm : m ∈ U) (hr : r ∈ U.erase m)
    (hrm : r < m) (hs : mass (U.erase m) < 2)
    {core rest : List Nat} (hd : core.Nodup) (he : core.toFinset=(U.erase m).erase r)
    (hrest : r ∈ rest) : rejectPair (weight core.toFinset) core.reverse rest r m = false := by
  have hh := leaf_bounds hp hc (mass_of_cycle hp cy) hm hr hrm hs
  dsimp only at hh
  obtain ⟨hsmall,_,hcap,_⟩ := hh
  have hmpos := (hp m hm).pos
  have hlast := hcap (m-1) (by omega)
  rw [show m-1+1=m by omega] at hlast
  rw [←he] at hsmall hlast
  have hpass : ¬(r ∉ rest ∨ 2*unit ≤ weight core.toFinset+atom r ∨
      weight core.toFinset+atom r+atom m+60 ≤ 2*unit) := by
        rintro (h | h | h)
        · exact h hrest
        · exact (Nat.not_le.mpr hsmall) h
        · exact (Nat.not_le.mpr hlast) h
  rw [rejectPair,if_neg hpass,List.any_eq_false]
  intro p hmem
  have hn : p ≠ 2 := by simp [extraHeads] at hmem; omega
  by_cases hpc : p ∈ core.reverse
  · have hset : core.reverse.toFinset=(U.erase m).erase r := by simpa using he
    have ha := List.mem_toFinset.mpr hpc
    rw [hset] at ha
    have hrn : r ∉ core.reverse := by
      intro hx
      have h := List.mem_toFinset.mpr hx
      rw [hset] at h
      exact (Finset.mem_erase.mp h).1 rfl
    have hi : (r::core.reverse).toFinset=U.erase m := by
      simp only [List.toFinset_cons,hset,Finset.insert_erase hr]
    have heq := cycle_core_xor hp cy hm (List.nodup_cons.mpr ⟨hrn,List.nodup_reverse.mpr hd⟩) hi
      (hs:=[p]) (by intro a h; simp only [List.mem_singleton] at h; subst a; exact ⟨mem_of_mem_erase ha,hn⟩)
    simp [hpc,tagOf,heq]
  · simp [hpc]

#print axioms genuine_pair_survives
end PairBits.CoreSearch
