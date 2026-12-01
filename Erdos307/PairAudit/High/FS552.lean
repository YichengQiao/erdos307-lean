import Erdos307.PairAudit.High.FC110
import Erdos307.PairAudit.High.FC111
import Erdos307.PairAudit.High.FC112
import Erdos307.PairAudit.High.FC113

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w552 : covered 552 := by
  change Span _ 0 53
  exact (join (join (span_of_segment b552_0) (span_of_segment b552_16)) (join (span_of_segment b552_32) (span_of_segment b552_48)))
theorem w553 : covered 553 := by
  change Span _ 0 1
  exact (span_of_segment b553_0)
theorem w554 : covered 554 := by
  change Span _ 0 8
  exact (span_of_segment b554_0)
theorem w555 : covered 555 := by
  change Span _ 0 2
  exact (span_of_segment b555_0)
theorem w556 : covered 556 := by
  change Span _ 0 14
  exact (span_of_segment b556_0)
theorem w557 : covered 557 := by
  change Span _ 0 4
  exact (span_of_segment b557_0)
theorem w558 : covered 558 := by
  change Span _ 0 26
  exact (join (span_of_segment b558_0) (span_of_segment b558_16))
theorem w559 : covered 559 := by
  change Span _ 0 1
  exact (span_of_segment b559_0)
theorem w560 : covered 560 := by
  change Span _ 0 2
  exact (span_of_segment b560_0)
theorem w561 : covered 561 := by
  change Span _ 0 1
  exact (span_of_segment b561_0)
theorem w562 : covered 562 := by
  change Span _ 0 14
  exact (span_of_segment b562_0)
theorem w563 : covered 563 := by
  change Span _ 0 4
  exact (span_of_segment b563_0)
theorem w564 : covered 564 := by
  change Span _ 0 2
  exact (span_of_segment b564_0)
theorem w565 : covered 565 := by
  change Span _ 0 1
  exact (span_of_segment b565_0)
theorem w566 : covered 566 := by
  change Span _ 0 1
  exact (span_of_segment b566_0)
theorem w567 : covered 567 := by
  change Span _ 0 2
  exact (span_of_segment b567_0)
theorem w568 : covered 568 := by
  change Span _ 0 1
  exact (span_of_segment b568_0)
theorem w569 : covered 569 := by
  change Span _ 0 3
  exact (span_of_segment b569_0)
theorem w570 : covered 570 := by
  change Span _ 0 1
  exact (span_of_segment b570_0)
theorem w571 : covered 571 := by
  change Span _ 0 7
  exact (span_of_segment b571_0)
theorem w572 : covered 572 := by
  change Span _ 0 1
  exact (span_of_segment b572_0)
theorem w573 : covered 573 := by
  change Span _ 0 7
  exact (span_of_segment b573_0)
theorem w574 : covered 574 := by
  change Span _ 0 10
  exact (span_of_segment b574_0)
theorem w575 : covered 575 := by
  change Span _ 0 1
  exact (span_of_segment b575_0)
theorem covers552 : Span covered 552 576 := (join (join (join (join (single (P := covered) (i := 552) w552) (join (single (P := covered) (i := 553) w553) (single (P := covered) (i := 554) w554))) (join (single (P := covered) (i := 555) w555) (join (single (P := covered) (i := 556) w556) (single (P := covered) (i := 557) w557)))) (join (join (single (P := covered) (i := 558) w558) (join (single (P := covered) (i := 559) w559) (single (P := covered) (i := 560) w560))) (join (single (P := covered) (i := 561) w561) (join (single (P := covered) (i := 562) w562) (single (P := covered) (i := 563) w563))))) (join (join (join (single (P := covered) (i := 564) w564) (join (single (P := covered) (i := 565) w565) (single (P := covered) (i := 566) w566))) (join (single (P := covered) (i := 567) w567) (join (single (P := covered) (i := 568) w568) (single (P := covered) (i := 569) w569)))) (join (join (single (P := covered) (i := 570) w570) (join (single (P := covered) (i := 571) w571) (single (P := covered) (i := 572) w572))) (join (single (P := covered) (i := 573) w573) (join (single (P := covered) (i := 574) w574) (single (P := covered) (i := 575) w575))))))
end PairBits.High.Registry.Fast
