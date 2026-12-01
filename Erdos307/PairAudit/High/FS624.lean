import Erdos307.PairAudit.High.FC118
import Erdos307.PairAudit.High.FC119
import Erdos307.PairAudit.High.FC120
import Erdos307.PairAudit.High.FC121
import Erdos307.PairAudit.High.FC122
import Erdos307.PairAudit.High.FC123
import Erdos307.PairAudit.High.FC124
import Erdos307.PairAudit.High.FC125
import Erdos307.PairAudit.High.FC126
import Erdos307.PairAudit.High.FC127
import Erdos307.PairAudit.High.FC128
import Erdos307.PairAudit.High.FC129
import Erdos307.PairAudit.High.FC130

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w624 : covered 624 := by
  change Span _ 0 1
  exact (span_of_segment b624_0)
theorem w625 : covered 625 := by
  change Span _ 0 5
  exact (span_of_segment b625_0)
theorem w626 : covered 626 := by
  change Span _ 0 3
  exact (span_of_segment b626_0)
theorem w627 : covered 627 := by
  change Span _ 0 2
  exact (span_of_segment b627_0)
theorem w628 : covered 628 := by
  change Span _ 0 1
  exact (span_of_segment b628_0)
theorem w629 : covered 629 := by
  change Span _ 0 10
  exact (span_of_segment b629_0)
theorem w630 : covered 630 := by
  change Span _ 0 3
  exact (span_of_segment b630_0)
theorem w631 : covered 631 := by
  change Span _ 0 6
  exact (span_of_segment b631_0)
theorem w632 : covered 632 := by
  change Span _ 0 1
  exact (span_of_segment b632_0)
theorem w633 : covered 633 := by
  change Span _ 0 1
  exact (span_of_segment b633_0)
theorem w634 : covered 634 := by
  change Span _ 0 2
  exact (span_of_segment b634_0)
theorem w635 : covered 635 := by
  change Span _ 0 10
  exact (span_of_segment b635_0)
theorem w636 : covered 636 := by
  change Span _ 0 1
  exact (span_of_segment b636_0)
theorem w637 : covered 637 := by
  change Span _ 0 12
  exact (span_of_segment b637_0)
theorem w638 : covered 638 := by
  change Span _ 0 11
  exact (span_of_segment b638_0)
theorem w639 : covered 639 := by
  change Span _ 0 1
  exact (span_of_segment b639_0)
theorem w640 : covered 640 := by
  change Span _ 0 3
  exact (span_of_segment b640_0)
theorem w641 : covered 641 := by
  change Span _ 0 459
  exact (join (join (join (join (span_of_segment b641_0) (join (span_of_segment b641_16) (span_of_segment b641_32))) (join (join (span_of_segment b641_48) (span_of_segment b641_64)) (join (span_of_segment b641_80) (span_of_segment b641_96)))) (join (join (span_of_segment b641_112) (join (span_of_segment b641_128) (span_of_segment b641_144))) (join (join (span_of_segment b641_160) (span_of_segment b641_176)) (join (span_of_segment b641_192) (span_of_segment b641_208))))) (join (join (join (span_of_segment b641_224) (join (span_of_segment b641_240) (span_of_segment b641_256))) (join (join (span_of_segment b641_272) (span_of_segment b641_288)) (join (span_of_segment b641_304) (span_of_segment b641_320)))) (join (join (join (span_of_segment b641_336) (span_of_segment b641_352)) (join (span_of_segment b641_368) (span_of_segment b641_384))) (join (join (span_of_segment b641_400) (span_of_segment b641_416)) (join (span_of_segment b641_432) (span_of_segment b641_448))))))
theorem w642 : covered 642 := by
  change Span _ 0 2
  exact (span_of_segment b642_0)
theorem w643 : covered 643 := by
  change Span _ 0 17
  exact (join (span_of_segment b643_0) (span_of_segment b643_16))
theorem w644 : covered 644 := by
  change Span _ 0 1
  exact (span_of_segment b644_0)
theorem w645 : covered 645 := by
  change Span _ 0 2
  exact (span_of_segment b645_0)
theorem w646 : covered 646 := by
  change Span _ 0 1
  exact (span_of_segment b646_0)
theorem w647 : covered 647 := by
  change Span _ 0 1
  exact (span_of_segment b647_0)
theorem covers624 : Span covered 624 648 := (join (join (join (join (single (P := covered) (i := 624) w624) (join (single (P := covered) (i := 625) w625) (single (P := covered) (i := 626) w626))) (join (single (P := covered) (i := 627) w627) (join (single (P := covered) (i := 628) w628) (single (P := covered) (i := 629) w629)))) (join (join (single (P := covered) (i := 630) w630) (join (single (P := covered) (i := 631) w631) (single (P := covered) (i := 632) w632))) (join (single (P := covered) (i := 633) w633) (join (single (P := covered) (i := 634) w634) (single (P := covered) (i := 635) w635))))) (join (join (join (single (P := covered) (i := 636) w636) (join (single (P := covered) (i := 637) w637) (single (P := covered) (i := 638) w638))) (join (single (P := covered) (i := 639) w639) (join (single (P := covered) (i := 640) w640) (single (P := covered) (i := 641) w641)))) (join (join (single (P := covered) (i := 642) w642) (join (single (P := covered) (i := 643) w643) (single (P := covered) (i := 644) w644))) (join (single (P := covered) (i := 645) w645) (join (single (P := covered) (i := 646) w646) (single (P := covered) (i := 647) w647))))))
end PairBits.High.Registry.Fast
