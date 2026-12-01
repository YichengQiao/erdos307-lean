import Erdos307.PairAudit.High.FC113
import Erdos307.PairAudit.High.FC114
import Erdos307.PairAudit.High.FC115

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w576 : covered 576 := by
  change Span _ 0 2
  exact (span_of_segment b576_0)
theorem w577 : covered 577 := by
  change Span _ 0 2
  exact (span_of_segment b577_0)
theorem w578 : covered 578 := by
  change Span _ 0 6
  exact (span_of_segment b578_0)
theorem w579 : covered 579 := by
  change Span _ 0 1
  exact (span_of_segment b579_0)
theorem w580 : covered 580 := by
  change Span _ 0 1
  exact (span_of_segment b580_0)
theorem w581 : covered 581 := by
  change Span _ 0 40
  exact (join (span_of_segment b581_0) (join (span_of_segment b581_16) (span_of_segment b581_32)))
theorem w582 : covered 582 := by
  change Span _ 0 1
  exact (span_of_segment b582_0)
theorem w583 : covered 583 := by
  change Span _ 0 1
  exact (span_of_segment b583_0)
theorem w584 : covered 584 := by
  change Span _ 0 2
  exact (span_of_segment b584_0)
theorem w585 : covered 585 := by
  change Span _ 0 3
  exact (span_of_segment b585_0)
theorem w586 : covered 586 := by
  change Span _ 0 1
  exact (span_of_segment b586_0)
theorem w587 : covered 587 := by
  change Span _ 0 3
  exact (span_of_segment b587_0)
theorem w588 : covered 588 := by
  change Span _ 0 1
  exact (span_of_segment b588_0)
theorem w589 : covered 589 := by
  change Span _ 0 3
  exact (span_of_segment b589_0)
theorem w590 : covered 590 := by
  change Span _ 0 1
  exact (span_of_segment b590_0)
theorem w591 : covered 591 := by
  change Span _ 0 3
  exact (span_of_segment b591_0)
theorem w592 : covered 592 := by
  change Span _ 0 2
  exact (span_of_segment b592_0)
theorem w593 : covered 593 := by
  change Span _ 0 2
  exact (span_of_segment b593_0)
theorem w594 : covered 594 := by
  change Span _ 0 2
  exact (span_of_segment b594_0)
theorem w595 : covered 595 := by
  change Span _ 0 1
  exact (span_of_segment b595_0)
theorem w596 : covered 596 := by
  change Span _ 0 1
  exact (span_of_segment b596_0)
theorem w597 : covered 597 := by
  change Span _ 0 8
  exact (span_of_segment b597_0)
theorem w598 : covered 598 := by
  change Span _ 0 1
  exact (span_of_segment b598_0)
theorem w599 : covered 599 := by
  change Span _ 0 2
  exact (span_of_segment b599_0)
theorem covers576 : Span covered 576 600 := (join (join (join (join (single (P := covered) (i := 576) w576) (join (single (P := covered) (i := 577) w577) (single (P := covered) (i := 578) w578))) (join (single (P := covered) (i := 579) w579) (join (single (P := covered) (i := 580) w580) (single (P := covered) (i := 581) w581)))) (join (join (single (P := covered) (i := 582) w582) (join (single (P := covered) (i := 583) w583) (single (P := covered) (i := 584) w584))) (join (single (P := covered) (i := 585) w585) (join (single (P := covered) (i := 586) w586) (single (P := covered) (i := 587) w587))))) (join (join (join (single (P := covered) (i := 588) w588) (join (single (P := covered) (i := 589) w589) (single (P := covered) (i := 590) w590))) (join (single (P := covered) (i := 591) w591) (join (single (P := covered) (i := 592) w592) (single (P := covered) (i := 593) w593)))) (join (join (single (P := covered) (i := 594) w594) (join (single (P := covered) (i := 595) w595) (single (P := covered) (i := 596) w596))) (join (single (P := covered) (i := 597) w597) (join (single (P := covered) (i := 598) w598) (single (P := covered) (i := 599) w599))))))
end PairBits.High.Registry.Fast
