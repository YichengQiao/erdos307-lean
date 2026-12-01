import Erdos307.PairAudit.High.FC161
import Erdos307.PairAudit.High.FC162
import Erdos307.PairAudit.High.FC163
import Erdos307.PairAudit.High.FC164

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w720 : covered 720 := by
  change Span _ 0 15
  exact (span_of_segment b720_0)
theorem w721 : covered 721 := by
  change Span _ 0 2
  exact (span_of_segment b721_0)
theorem w722 : covered 722 := by
  change Span _ 0 7
  exact (span_of_segment b722_0)
theorem w723 : covered 723 := by
  change Span _ 0 2
  exact (span_of_segment b723_0)
theorem w724 : covered 724 := by
  change Span _ 0 21
  exact (join (span_of_segment b724_0) (span_of_segment b724_16))
theorem w725 : covered 725 := by
  change Span _ 0 1
  exact (span_of_segment b725_0)
theorem w726 : covered 726 := by
  change Span _ 0 4
  exact (span_of_segment b726_0)
theorem w727 : covered 727 := by
  change Span _ 0 4
  exact (span_of_segment b727_0)
theorem w728 : covered 728 := by
  change Span _ 0 2
  exact (span_of_segment b728_0)
theorem w729 : covered 729 := by
  change Span _ 0 2
  exact (span_of_segment b729_0)
theorem w730 : covered 730 := by
  change Span _ 0 1
  exact (span_of_segment b730_0)
theorem w731 : covered 731 := by
  change Span _ 0 2
  exact (span_of_segment b731_0)
theorem w732 : covered 732 := by
  change Span _ 0 8
  exact (span_of_segment b732_0)
theorem w733 : covered 733 := by
  change Span _ 0 33
  exact (join (span_of_segment b733_0) (join (span_of_segment b733_16) (span_of_segment b733_32)))
theorem w734 : covered 734 := by
  change Span _ 0 16
  exact (span_of_segment b734_0)
theorem w735 : covered 735 := by
  change Span _ 0 2
  exact (span_of_segment b735_0)
theorem w736 : covered 736 := by
  change Span _ 0 1
  exact (span_of_segment b736_0)
theorem w737 : covered 737 := by
  change Span _ 0 3
  exact (span_of_segment b737_0)
theorem w738 : covered 738 := by
  change Span _ 0 4
  exact (span_of_segment b738_0)
theorem w739 : covered 739 := by
  change Span _ 0 3
  exact (span_of_segment b739_0)
theorem w740 : covered 740 := by
  change Span _ 0 1
  exact (span_of_segment b740_0)
theorem w741 : covered 741 := by
  change Span _ 0 1
  exact (span_of_segment b741_0)
theorem w742 : covered 742 := by
  change Span _ 0 4
  exact (span_of_segment b742_0)
theorem w743 : covered 743 := by
  change Span _ 0 5
  exact (span_of_segment b743_0)
theorem covers720 : Span covered 720 744 := (join (join (join (join (single (P := covered) (i := 720) w720) (join (single (P := covered) (i := 721) w721) (single (P := covered) (i := 722) w722))) (join (single (P := covered) (i := 723) w723) (join (single (P := covered) (i := 724) w724) (single (P := covered) (i := 725) w725)))) (join (join (single (P := covered) (i := 726) w726) (join (single (P := covered) (i := 727) w727) (single (P := covered) (i := 728) w728))) (join (single (P := covered) (i := 729) w729) (join (single (P := covered) (i := 730) w730) (single (P := covered) (i := 731) w731))))) (join (join (join (single (P := covered) (i := 732) w732) (join (single (P := covered) (i := 733) w733) (single (P := covered) (i := 734) w734))) (join (single (P := covered) (i := 735) w735) (join (single (P := covered) (i := 736) w736) (single (P := covered) (i := 737) w737)))) (join (join (single (P := covered) (i := 738) w738) (join (single (P := covered) (i := 739) w739) (single (P := covered) (i := 740) w740))) (join (single (P := covered) (i := 741) w741) (join (single (P := covered) (i := 742) w742) (single (P := covered) (i := 743) w743))))))
end PairBits.High.Registry.Fast
