import Erdos307.PairAudit.Low.G00
import Erdos307.PairAudit.Low.G01
import Erdos307.PairAudit.Low.G02
import Erdos307.PairAudit.Low.G03
import Erdos307.PairAudit.Low.G04
import Erdos307.PairAudit.Low.G05
import Erdos307.PairAudit.Low.G06
import Erdos307.PairAudit.Low.G07
import Erdos307.PairAudit.Low.G08
import Erdos307.PairAudit.Low.G09
import Erdos307.PairAudit.Low.G10
import Erdos307.PairAudit.Low.G11
import Erdos307.PairAudit.Low.G12
import Erdos307.PairAudit.Low.G13
import Erdos307.PairAudit.Low.G14
import Erdos307.PairAudit.Low.G15
import Erdos307.PairAudit.Low.G16
import Erdos307.PairAudit.Low.G17
import Erdos307.PairAudit.Low.G18
import Erdos307.PairAudit.Low.G19

namespace PairBits.Low.Fixed
open PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem complete {m : Nat} (hm : Odd m) (hbound : m ≤ 200000) (hu : ∀ a ∈ heads, ¬a.p ∣ m) :
    ∃ i < keys.length, keys.atIndex i = key (code (heads.map Char.p) (fun p => negative p m)) m := by
  obtain ⟨t,ht⟩ := hm
  have ht' : t < 100000 := by omega
  have hgroups : ∀ g < 20, rangeOK heads ranks keys (g*5000) 5000 = true := by
    intro g hg
    interval_cases g
    · exact group00
    · exact group01
    · exact group02
    · exact group03
    · exact group04
    · exact group05
    · exact group06
    · exact group07
    · exact group08
    · exact group09
    · exact group10
    · exact group11
    · exact group12
    · exact group13
    · exact group14
    · exact group15
    · exact group16
    · exact group17
    · exact group18
    · exact group19
  have hq : t/5000 < 20 := by omega
  have hhit := range_at (t := t) (hgroups (t/5000) hq) (by omega) (by omega)
  rw [ht] at hu ⊢
  rw [← signature_eq heads (List.all_eq_true.mp head_checks)]
  exact accounted_sound hhit hu
end PairBits.Low.Fixed
