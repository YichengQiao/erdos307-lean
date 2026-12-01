import Erdos307.PairAudit.LargeTree.All
import Erdos307.PairAudit.High.FastRegistry

namespace PairBits.CoreSearch.Numerical
open Erdos307 Finset

theorem excluded_above_2000 {U : Finset Nat} (hp : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    {m : Nat} (hm : m ∈ U) (hmax : ∀ p ∈ U,p ≤ m)
    (hs : mass (U.erase m) < 2) (hmgt : 2000 < m) : ¬IsCycle U := by
  have hcard : (U.erase m).card=59 := by rw [card_erase_of_mem hm,hc]
  have hne : (U.erase m).Nonempty := Finset.card_pos.mp (by omega)
  let r := (U.erase m).max' hne
  have hr : r ∈ U.erase m := max'_mem _ _
  have hrunner : ∀ p ∈ U.erase m,p ≤ r := fun p h => le_max' (U.erase m) p h
  have hrm := lt_of_le_of_ne (hmax r (mem_of_mem_erase hr)) (mem_erase.mp hr).1
  exact large_sector_of_check High.Registry.Fast.all_covered Tree.verifiedHigh hp hc hm hr hrm hrunner hs hmgt

#print axioms Tree.verifiedHigh
#print axioms excluded_above_2000
end PairBits.CoreSearch.Numerical
