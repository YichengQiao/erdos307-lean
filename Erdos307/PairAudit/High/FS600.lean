import Erdos307.PairAudit.High.FC115
import Erdos307.PairAudit.High.FC116
import Erdos307.PairAudit.High.FC117
import Erdos307.PairAudit.High.FC118

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w600 : covered 600 := by
  change Span _ 0 3
  exact (span_of_segment b600_0)
theorem w601 : covered 601 := by
  change Span _ 0 4
  exact (span_of_segment b601_0)
theorem w602 : covered 602 := by
  change Span _ 0 4
  exact (span_of_segment b602_0)
theorem w603 : covered 603 := by
  change Span _ 0 2
  exact (span_of_segment b603_0)
theorem w604 : covered 604 := by
  change Span _ 0 1
  exact (span_of_segment b604_0)
theorem w605 : covered 605 := by
  change Span _ 0 36
  exact (join (span_of_segment b605_0) (join (span_of_segment b605_16) (span_of_segment b605_32)))
theorem w606 : covered 606 := by
  change Span _ 0 1
  exact (span_of_segment b606_0)
theorem w607 : covered 607 := by
  change Span _ 0 2
  exact (span_of_segment b607_0)
theorem w608 : covered 608 := by
  change Span _ 0 1
  exact (span_of_segment b608_0)
theorem w609 : covered 609 := by
  change Span _ 0 1
  exact (span_of_segment b609_0)
theorem w610 : covered 610 := by
  change Span _ 0 1
  exact (span_of_segment b610_0)
theorem w611 : covered 611 := by
  change Span _ 0 1
  exact (span_of_segment b611_0)
theorem w612 : covered 612 := by
  change Span _ 0 2
  exact (span_of_segment b612_0)
theorem w613 : covered 613 := by
  change Span _ 0 1
  exact (span_of_segment b613_0)
theorem w614 : covered 614 := by
  change Span _ 0 2
  exact (span_of_segment b614_0)
theorem w615 : covered 615 := by
  change Span _ 0 5
  exact (span_of_segment b615_0)
theorem w616 : covered 616 := by
  change Span _ 0 4
  exact (span_of_segment b616_0)
theorem w617 : covered 617 := by
  change Span _ 0 4
  exact (span_of_segment b617_0)
theorem w618 : covered 618 := by
  change Span _ 0 41
  exact (join (span_of_segment b618_0) (join (span_of_segment b618_16) (span_of_segment b618_32)))
theorem w619 : covered 619 := by
  change Span _ 0 1
  exact (span_of_segment b619_0)
theorem w620 : covered 620 := by
  change Span _ 0 2
  exact (span_of_segment b620_0)
theorem w621 : covered 621 := by
  change Span _ 0 14
  exact (span_of_segment b621_0)
theorem w622 : covered 622 := by
  change Span _ 0 2
  exact (span_of_segment b622_0)
theorem w623 : covered 623 := by
  change Span _ 0 2
  exact (span_of_segment b623_0)
theorem covers600 : Span covered 600 624 := (join (join (join (join (single (P := covered) (i := 600) w600) (join (single (P := covered) (i := 601) w601) (single (P := covered) (i := 602) w602))) (join (single (P := covered) (i := 603) w603) (join (single (P := covered) (i := 604) w604) (single (P := covered) (i := 605) w605)))) (join (join (single (P := covered) (i := 606) w606) (join (single (P := covered) (i := 607) w607) (single (P := covered) (i := 608) w608))) (join (single (P := covered) (i := 609) w609) (join (single (P := covered) (i := 610) w610) (single (P := covered) (i := 611) w611))))) (join (join (join (single (P := covered) (i := 612) w612) (join (single (P := covered) (i := 613) w613) (single (P := covered) (i := 614) w614))) (join (single (P := covered) (i := 615) w615) (join (single (P := covered) (i := 616) w616) (single (P := covered) (i := 617) w617)))) (join (join (single (P := covered) (i := 618) w618) (join (single (P := covered) (i := 619) w619) (single (P := covered) (i := 620) w620))) (join (single (P := covered) (i := 621) w621) (join (single (P := covered) (i := 622) w622) (single (P := covered) (i := 623) w623))))))
end PairBits.High.Registry.Fast
