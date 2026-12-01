import Erdos307.PairAudit.High.FC135
import Erdos307.PairAudit.High.FC136
import Erdos307.PairAudit.High.FC137
import Erdos307.PairAudit.High.FC138
import Erdos307.PairAudit.High.FC139
import Erdos307.PairAudit.High.FC140

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w672 : covered 672 := by
  change Span _ 0 2
  exact (span_of_segment b672_0)
theorem w673 : covered 673 := by
  change Span _ 0 2
  exact (span_of_segment b673_0)
theorem w674 : covered 674 := by
  change Span _ 0 1
  exact (span_of_segment b674_0)
theorem w675 : covered 675 := by
  change Span _ 0 1
  exact (span_of_segment b675_0)
theorem w676 : covered 676 := by
  change Span _ 0 4
  exact (span_of_segment b676_0)
theorem w677 : covered 677 := by
  change Span _ 0 1
  exact (span_of_segment b677_0)
theorem w678 : covered 678 := by
  change Span _ 0 2
  exact (span_of_segment b678_0)
theorem w679 : covered 679 := by
  change Span _ 0 1
  exact (span_of_segment b679_0)
theorem w680 : covered 680 := by
  change Span _ 0 81
  exact (join (join (span_of_segment b680_0) (join (span_of_segment b680_16) (span_of_segment b680_32))) (join (span_of_segment b680_48) (join (span_of_segment b680_64) (span_of_segment b680_80))))
theorem w681 : covered 681 := by
  change Span _ 0 1
  exact (span_of_segment b681_0)
theorem w682 : covered 682 := by
  change Span _ 0 3
  exact (span_of_segment b682_0)
theorem w683 : covered 683 := by
  change Span _ 0 1
  exact (span_of_segment b683_0)
theorem w684 : covered 684 := by
  change Span _ 0 14
  exact (span_of_segment b684_0)
theorem w685 : covered 685 := by
  change Span _ 0 2
  exact (span_of_segment b685_0)
theorem w686 : covered 686 := by
  change Span _ 0 3
  exact (span_of_segment b686_0)
theorem w687 : covered 687 := by
  change Span _ 0 64
  exact (join (join (span_of_segment b687_0) (span_of_segment b687_16)) (join (span_of_segment b687_32) (span_of_segment b687_48)))
theorem w688 : covered 688 := by
  change Span _ 0 1
  exact (span_of_segment b688_0)
theorem w689 : covered 689 := by
  change Span _ 0 11
  exact (span_of_segment b689_0)
theorem w690 : covered 690 := by
  change Span _ 0 4
  exact (span_of_segment b690_0)
theorem w691 : covered 691 := by
  change Span _ 0 9
  exact (span_of_segment b691_0)
theorem w692 : covered 692 := by
  change Span _ 0 2
  exact (span_of_segment b692_0)
theorem w693 : covered 693 := by
  change Span _ 0 2
  exact (span_of_segment b693_0)
theorem w694 : covered 694 := by
  change Span _ 0 11
  exact (span_of_segment b694_0)
theorem w695 : covered 695 := by
  change Span _ 0 1
  exact (span_of_segment b695_0)
theorem covers672 : Span covered 672 696 := (join (join (join (join (single (P := covered) (i := 672) w672) (join (single (P := covered) (i := 673) w673) (single (P := covered) (i := 674) w674))) (join (single (P := covered) (i := 675) w675) (join (single (P := covered) (i := 676) w676) (single (P := covered) (i := 677) w677)))) (join (join (single (P := covered) (i := 678) w678) (join (single (P := covered) (i := 679) w679) (single (P := covered) (i := 680) w680))) (join (single (P := covered) (i := 681) w681) (join (single (P := covered) (i := 682) w682) (single (P := covered) (i := 683) w683))))) (join (join (join (single (P := covered) (i := 684) w684) (join (single (P := covered) (i := 685) w685) (single (P := covered) (i := 686) w686))) (join (single (P := covered) (i := 687) w687) (join (single (P := covered) (i := 688) w688) (single (P := covered) (i := 689) w689)))) (join (join (single (P := covered) (i := 690) w690) (join (single (P := covered) (i := 691) w691) (single (P := covered) (i := 692) w692))) (join (single (P := covered) (i := 693) w693) (join (single (P := covered) (i := 694) w694) (single (P := covered) (i := 695) w695))))))
end PairBits.High.Registry.Fast
