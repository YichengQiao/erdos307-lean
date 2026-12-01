import Erdos307.PairAudit.High.FC164

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w744 : covered 744 := by
  change Span _ 0 5
  exact (span_of_segment b744_0)
theorem w745 : covered 745 := by
  change Span _ 0 31
  exact (join (span_of_segment b745_0) (span_of_segment b745_16))
theorem covers744 : Span covered 744 746 := (join (single (P := covered) (i := 744) w744) (single (P := covered) (i := 745) w745))
end PairBits.High.Registry.Fast
