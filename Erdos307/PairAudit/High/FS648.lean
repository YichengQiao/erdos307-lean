import Erdos307.PairAudit.High.FC130
import Erdos307.PairAudit.High.FC131
import Erdos307.PairAudit.High.FC132
import Erdos307.PairAudit.High.FC133
import Erdos307.PairAudit.High.FC134
import Erdos307.PairAudit.High.FC135

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w648 : covered 648 := by
  change Span _ 0 1
  exact (span_of_segment b648_0)
theorem w649 : covered 649 := by
  change Span _ 0 44
  exact (join (span_of_segment b649_0) (join (span_of_segment b649_16) (span_of_segment b649_32)))
theorem w650 : covered 650 := by
  change Span _ 0 11
  exact (span_of_segment b650_0)
theorem w651 : covered 651 := by
  change Span _ 0 2
  exact (span_of_segment b651_0)
theorem w652 : covered 652 := by
  change Span _ 0 1
  exact (span_of_segment b652_0)
theorem w653 : covered 653 := by
  change Span _ 0 2
  exact (span_of_segment b653_0)
theorem w654 : covered 654 := by
  change Span _ 0 2
  exact (span_of_segment b654_0)
theorem w655 : covered 655 := by
  change Span _ 0 1
  exact (span_of_segment b655_0)
theorem w656 : covered 656 := by
  change Span _ 0 19
  exact (join (span_of_segment b656_0) (span_of_segment b656_16))
theorem w657 : covered 657 := by
  change Span _ 0 3
  exact (span_of_segment b657_0)
theorem w658 : covered 658 := by
  change Span _ 0 2
  exact (span_of_segment b658_0)
theorem w659 : covered 659 := by
  change Span _ 0 1
  exact (span_of_segment b659_0)
theorem w660 : covered 660 := by
  change Span _ 0 7
  exact (span_of_segment b660_0)
theorem w661 : covered 661 := by
  change Span _ 0 3
  exact (span_of_segment b661_0)
theorem w662 : covered 662 := by
  change Span _ 0 9
  exact (span_of_segment b662_0)
theorem w663 : covered 663 := by
  change Span _ 0 21
  exact (join (span_of_segment b663_0) (span_of_segment b663_16))
theorem w664 : covered 664 := by
  change Span _ 0 2
  exact (span_of_segment b664_0)
theorem w665 : covered 665 := by
  change Span _ 0 12
  exact (span_of_segment b665_0)
theorem w666 : covered 666 := by
  change Span _ 0 1
  exact (span_of_segment b666_0)
theorem w667 : covered 667 := by
  change Span _ 0 51
  exact (join (join (span_of_segment b667_0) (span_of_segment b667_16)) (join (span_of_segment b667_32) (span_of_segment b667_48)))
theorem w668 : covered 668 := by
  change Span _ 0 2
  exact (span_of_segment b668_0)
theorem w669 : covered 669 := by
  change Span _ 0 2
  exact (span_of_segment b669_0)
theorem w670 : covered 670 := by
  change Span _ 0 11
  exact (span_of_segment b670_0)
theorem w671 : covered 671 := by
  change Span _ 0 4
  exact (span_of_segment b671_0)
theorem covers648 : Span covered 648 672 := (join (join (join (join (single (P := covered) (i := 648) w648) (join (single (P := covered) (i := 649) w649) (single (P := covered) (i := 650) w650))) (join (single (P := covered) (i := 651) w651) (join (single (P := covered) (i := 652) w652) (single (P := covered) (i := 653) w653)))) (join (join (single (P := covered) (i := 654) w654) (join (single (P := covered) (i := 655) w655) (single (P := covered) (i := 656) w656))) (join (single (P := covered) (i := 657) w657) (join (single (P := covered) (i := 658) w658) (single (P := covered) (i := 659) w659))))) (join (join (join (single (P := covered) (i := 660) w660) (join (single (P := covered) (i := 661) w661) (single (P := covered) (i := 662) w662))) (join (single (P := covered) (i := 663) w663) (join (single (P := covered) (i := 664) w664) (single (P := covered) (i := 665) w665)))) (join (join (single (P := covered) (i := 666) w666) (join (single (P := covered) (i := 667) w667) (single (P := covered) (i := 668) w668))) (join (single (P := covered) (i := 669) w669) (join (single (P := covered) (i := 670) w670) (single (P := covered) (i := 671) w671))))))
end PairBits.High.Registry.Fast
