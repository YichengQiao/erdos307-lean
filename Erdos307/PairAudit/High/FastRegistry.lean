import Erdos307.PairAudit.High.FastRule
import Erdos307.PairAudit.High.FS000
import Erdos307.PairAudit.High.FS024
import Erdos307.PairAudit.High.FS048
import Erdos307.PairAudit.High.FS072
import Erdos307.PairAudit.High.FS096
import Erdos307.PairAudit.High.FS120
import Erdos307.PairAudit.High.FS144
import Erdos307.PairAudit.High.FS168
import Erdos307.PairAudit.High.FS192
import Erdos307.PairAudit.High.FS216
import Erdos307.PairAudit.High.FS240
import Erdos307.PairAudit.High.FS264
import Erdos307.PairAudit.High.FS288
import Erdos307.PairAudit.High.FS312
import Erdos307.PairAudit.High.FS336
import Erdos307.PairAudit.High.FS360
import Erdos307.PairAudit.High.FS384
import Erdos307.PairAudit.High.FS408
import Erdos307.PairAudit.High.FS432
import Erdos307.PairAudit.High.FS456
import Erdos307.PairAudit.High.FS480
import Erdos307.PairAudit.High.FS504
import Erdos307.PairAudit.High.FS528
import Erdos307.PairAudit.High.FS552
import Erdos307.PairAudit.High.FS576
import Erdos307.PairAudit.High.FS600
import Erdos307.PairAudit.High.FS624
import Erdos307.PairAudit.High.FS648
import Erdos307.PairAudit.High.FS672
import Erdos307.PairAudit.High.FS696
import Erdos307.PairAudit.High.FS720
import Erdos307.PairAudit.High.FS744

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem all_covered : Span covered 0 746 := (join (join (join (join (join covers000 covers024) (join covers048 covers072)) (join (join covers096 covers120) (join covers144 covers168))) (join (join (join covers192 covers216) (join covers240 covers264)) (join (join covers288 covers312) (join covers336 covers360)))) (join (join (join (join covers384 covers408) (join covers432 covers456)) (join (join covers480 covers504) (join covers528 covers552))) (join (join (join covers576 covers600) (join covers624 covers648)) (join (join covers672 covers696) (join covers720 covers744)))))

theorem _root_.PairBits.High.Registry.inspect_sound {m cap tag : Nat} {accept : Nat → Bool}
    (hp : m.Prime) (hlo : 200001≤m) (hhi : m≤cap)
    (ht : code (Fixed.heads.map Char.p) (fun p => negative p m)=tag)
    (h : inspect tag cap accept=true) : accept m=true := inspect_of_cover all_covered hp hlo hhi ht h
#print axioms PairBits.High.Registry.inspect_sound

end PairBits.High.Registry.Fast
