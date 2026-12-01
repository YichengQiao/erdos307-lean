import Erdos307.PairAudit.Low.All
import Erdos307.PairAudit.LowBounds

namespace PairBits.Low.Fixed
open PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem ordered : increasing keys = true := by decide +kernel
theorem count : keys.length = 23365 := rfl

/-- A successful binary lookup eliminates every eligible odd tail in the
requested interval with the supplied complete signature. -/
theorem empty_interval {target lower upper m : Nat} (hm : Odd m)
    (cap : m ≤ 200000) (hu : ∀ a ∈ heads, ¬a.p ∣ m)
    (hsig : code (heads.map Char.p) (fun p => negative p m) = target)
    (hlo : lower ≤ m) (hhi : m ≤ upper)
    (hgap : rejectInterval keys (key target lower) (key target upper) = true) : False := by
  obtain ⟨i,hi,hk⟩ := complete hm cap hu
  have h := reject_sound ordered hgap hi
  rw [hk,hsig] at h
  exact h ⟨by unfold key; omega, by unfold key; omega⟩

#print axioms complete
#print axioms ordered
#print axioms empty_interval
end PairBits.Low.Fixed
