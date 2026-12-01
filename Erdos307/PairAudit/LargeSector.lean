import Erdos307.PairAudit.AboveCore
import Erdos307.PairAudit.SmallSector
import Erdos307.PairAudit.Low.Middle
import Erdos307.PairAudit.High.FastRule

namespace PairBits.CoreSearch.Numerical
open Erdos307 Finset
set_option maxRecDepth 8192

def highRow (cur sig : Nat) (rev rest : List Nat) (r : Nat) : Bool :=
  let w := cur+atom r
  if 2*unit ≤ w ∨ w+atom 2001+60 ≤ 2*unit then true else
    let delta := 2*unit-w-59
    let cap := unit/delta
    let key := tag r ^^^ sig
    let callback := rejectPair cur rev rest r
    decide (0 < delta) && Low.Fixed.inspectWindow key 2001 (min cap 200000) callback &&
      (decide (cap ≤ 200000) || High.Registry.inspect key cap callback)

def scanRows (cur : Nat) (check : Nat → Bool) : List Nat → Bool
  | [] => true
  | x::xs =>
    if 0 < x ∧ cur+atom x+atom 2001+60 ≤ 2*unit then true else check x && scanRows cur check xs

theorem scanRows_at {cur r : Nat} {check : Nat → Bool} {xs : List Nat}
    (horder : xs.Pairwise (· < ·)) (hr : r ∈ xs) (hbound : 2*unit < cur+atom r+atom 2001+60)
    (h : scanRows cur check xs=true) : check r=true := by
  induction xs with
  | nil => simp at hr
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp horder
    have hxr : x ≤ r := (List.mem_cons.mp hr).elim (fun e => e.ge) (fun ht => (hh.1 r ht).le)
    have hok : ¬(0 < x ∧ cur+atom x+atom 2001+60 ≤ 2*unit) := by
      rintro ⟨hpos,hcut⟩
      have hatom : atom r ≤ atom x := Nat.div_le_div_left hxr hpos
      omega
    rw [scanRows,if_neg hok,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | ht
    · exact h.1
    · exact ih hh.2 ht h.2

def largeTest : Leaf := fun cur sig rev rest => scanRows cur (highRow cur sig rev rest) rest

def executeLarge := highWalk tag largeTest choices 31 (isum initial)
  (initial.foldl (fun k p => k ^^^ tag p) 0) initial.reverse

theorem large_sector_of_check (covered : High.Registry.Span High.Registry.Fast.covered 0 746)
    (checks : executeLarge=true) {U : Finset Nat} (hp : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    {m r : Nat} (hm : m ∈ U) (hr : r ∈ U.erase m) (hrm : r < m)
    (hmax : ∀ p ∈ U.erase m,p ≤ r) (hs : mass (U.erase m) < 2)
    (hmgt : 2000 < m) : ¬IsCycle U := by
  intro cy
  have hx : highRun (tagOf heads) largeTest=true := by
    unfold executeLarge at checks
    rw [tag_eq,choices_eq,initial_eq] at checks
    exact checks
  obtain ⟨core,rest,hd,he,horder,hr',hits⟩ := highRun_complete hp hc cy hm hr hrm hmax hs hmgt heads
    (head_mem hp hc cy hm hrm hmax) largeTest hx
  have bounds := leaf_bounds hp hc (mass_of_cycle hp cy) hm hr hrm hs
  dsimp only at bounds
  rw [←he] at bounds
  obtain ⟨hlow,_,hgap,hcap⟩ := bounds
  have hbig := hgap 2000 hmgt
  have hrow := scanRows_at horder hr' hbig hits
  let w := weight core.toFinset+atom r
  let d := 2*unit-w-59
  let cap := unit/d
  let cb := rejectPair (weight core.toFinset) core.reverse rest r
  have hguard : ¬(2*unit ≤ w ∨ w+atom 2001+60 ≤ 2*unit) := by
    exact not_or.mpr ⟨Nat.not_le.mpr hlow,Nat.not_le.mpr hbig⟩
  change highRow _ _ _ _ _=true at hrow
  unfold highRow at hrow
  dsimp only at hrow
  rw [if_neg hguard] at hrow
  obtain ⟨hleft,hright⟩ := Bool.and_eq_true_iff.mp hrow
  obtain ⟨hpos,hmiddle⟩ := Bool.and_eq_true_iff.mp hleft
  have hlim : m ≤ cap := hcap (of_decide_eq_true hpos)
  have hkey : tag r ^^^ (tagOf heads r ^^^ tagOf heads m) = tagOf heads m := by
    rw [tag_eq,←Nat.xor_assoc]
    simp
  have hpass : cb m=true := by
    by_cases hlow' : m≤200000
    · apply Low.Fixed.inspectWindow_sound (hp m hm) hmgt hlow' hmgt (le_min hlim hlow') hkey.symm
      exact hmiddle
    · have hn : ¬cap≤200000 := by omega
      have hok : High.Registry.inspect (tag r ^^^ (tagOf heads r ^^^ tagOf heads m)) cap cb=true := by
        change (decide (cap≤200000) || High.Registry.inspect (tag r ^^^ (tagOf heads r ^^^ tagOf heads m)) cap cb)=true at hright
        simpa only [decide_eq_false hn,Bool.false_or] using hright
      exact High.Registry.Fast.inspect_of_cover covered (hp m hm) (by omega) hlim hkey.symm hok
  have hfalse := genuine_pair_survives hp hc cy hm hr hrm hs hd.nodup he hr'
  exact Bool.noConfusion (hfalse.symm.trans hpass)

#print axioms large_sector_of_check

theorem pair_empty_of_checks (small : execute smallTest=true)
    (covered : High.Registry.Span High.Registry.Fast.covered 0 746)
    (large : executeLarge=true) : PairSectorEmpty := by
  intro U hp hc m hm hmax hs
  have hcard : (U.erase m).card=59 := by rw [card_erase_of_mem hm,hc]
  have hne : (U.erase m).Nonempty := Finset.card_pos.mp (by omega)
  let r := (U.erase m).max' hne
  have hr : r ∈ U.erase m := max'_mem _ _
  have hrunner : ∀ p ∈ U.erase m,p ≤ r := fun p h => le_max' (U.erase m) p h
  have hrm : r < m := lt_of_le_of_ne (hmax r (mem_of_mem_erase hr)) (mem_erase.mp hr).1
  by_cases h : m≤2000
  · exact small_sector_of_check small hp hc hm hr hrm hrunner hs h
  · exact large_sector_of_check covered large hp hc hm hr hrm hrunner hs (Nat.lt_of_not_ge h)

#print axioms pair_empty_of_checks
end PairBits.CoreSearch.Numerical
