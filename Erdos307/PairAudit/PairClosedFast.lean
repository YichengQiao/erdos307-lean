import Erdos307.PairAudit.FastTree.All
import Erdos307.PairAudit.HighSolved

namespace PairBits.CoreSearch.Numerical
open Erdos307 Finset

theorem pair_sector_empty_fast : PairSectorEmpty := by
  intro U hp hc m hm hmax hs
  by_cases h : m ≤ 2000
  · have hcard : (U.erase m).card=59 := by rw [card_erase_of_mem hm,hc]
    have hne : (U.erase m).Nonempty := Finset.card_pos.mp (by omega)
    let r := (U.erase m).max' hne
    have hr : r ∈ U.erase m := max'_mem _ _
    have hrunner : ∀ p ∈ U.erase m,p ≤ r := fun p h => le_max' (U.erase m) p h
    have hrm := lt_of_le_of_ne (hmax r (mem_of_mem_erase hr)) (mem_erase.mp hr).1
    exact small_filtered_of_check FastTree.verified hp hc hm hr hrm hrunner hs h
  · exact fun cy => excluded_above_2000 hp hc hm hmax hs (Nat.lt_of_not_ge h) cy

#print axioms FastTree.verified
#print axioms pair_sector_empty_fast
end PairBits.CoreSearch.Numerical
