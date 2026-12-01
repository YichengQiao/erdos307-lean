import Erdos307.PairAudit.High.FC022
import Erdos307.PairAudit.High.FC023
import Erdos307.PairAudit.High.FC024
import Erdos307.PairAudit.High.FC025
import Erdos307.PairAudit.High.FC026

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w096 : covered 96 := by
  change Span _ 0 1
  exact (span_of_segment b096_0)
theorem w097 : covered 97 := by
  change Span _ 0 7
  exact (span_of_segment b097_0)
theorem w098 : covered 98 := by
  change Span _ 0 33
  exact (join (span_of_segment b098_0) (join (span_of_segment b098_16) (span_of_segment b098_32)))
theorem w099 : covered 99 := by
  change Span _ 0 1
  exact (span_of_segment b099_0)
theorem w100 : covered 100 := by
  change Span _ 0 3
  exact (span_of_segment b100_0)
theorem w101 : covered 101 := by
  change Span _ 0 6
  exact (span_of_segment b101_0)
theorem w102 : covered 102 := by
  change Span _ 0 2
  exact (span_of_segment b102_0)
theorem w103 : covered 103 := by
  change Span _ 0 3
  exact (span_of_segment b103_0)
theorem w104 : covered 104 := by
  change Span _ 0 1
  exact (span_of_segment b104_0)
theorem w105 : covered 105 := by
  change Span _ 0 1
  exact (span_of_segment b105_0)
theorem w106 : covered 106 := by
  change Span _ 0 1
  exact (span_of_segment b106_0)
theorem w107 : covered 107 := by
  change Span _ 0 1
  exact (span_of_segment b107_0)
theorem w108 : covered 108 := by
  change Span _ 0 1
  exact (span_of_segment b108_0)
theorem w109 : covered 109 := by
  change Span _ 0 8
  exact (span_of_segment b109_0)
theorem w110 : covered 110 := by
  change Span _ 0 1
  exact (span_of_segment b110_0)
theorem w111 : covered 111 := by
  change Span _ 0 3
  exact (span_of_segment b111_0)
theorem w112 : covered 112 := by
  change Span _ 0 10
  exact (span_of_segment b112_0)
theorem w113 : covered 113 := by
  change Span _ 0 98
  exact (join (join (span_of_segment b113_0) (join (span_of_segment b113_16) (span_of_segment b113_32))) (join (join (span_of_segment b113_48) (span_of_segment b113_64)) (join (span_of_segment b113_80) (span_of_segment b113_96))))
theorem w114 : covered 114 := by
  change Span _ 0 2
  exact (span_of_segment b114_0)
theorem w115 : covered 115 := by
  change Span _ 0 2
  exact (span_of_segment b115_0)
theorem w116 : covered 116 := by
  change Span _ 0 3
  exact (span_of_segment b116_0)
theorem w117 : covered 117 := by
  change Span _ 0 1
  exact (span_of_segment b117_0)
theorem w118 : covered 118 := by
  change Span _ 0 2
  exact (span_of_segment b118_0)
theorem w119 : covered 119 := by
  change Span _ 0 1
  exact (span_of_segment b119_0)
theorem covers096 : Span covered 96 120 := (join (join (join (join (single (P := covered) (i := 96) w096) (join (single (P := covered) (i := 97) w097) (single (P := covered) (i := 98) w098))) (join (single (P := covered) (i := 99) w099) (join (single (P := covered) (i := 100) w100) (single (P := covered) (i := 101) w101)))) (join (join (single (P := covered) (i := 102) w102) (join (single (P := covered) (i := 103) w103) (single (P := covered) (i := 104) w104))) (join (single (P := covered) (i := 105) w105) (join (single (P := covered) (i := 106) w106) (single (P := covered) (i := 107) w107))))) (join (join (join (single (P := covered) (i := 108) w108) (join (single (P := covered) (i := 109) w109) (single (P := covered) (i := 110) w110))) (join (single (P := covered) (i := 111) w111) (join (single (P := covered) (i := 112) w112) (single (P := covered) (i := 113) w113)))) (join (join (single (P := covered) (i := 114) w114) (join (single (P := covered) (i := 115) w115) (single (P := covered) (i := 116) w116))) (join (single (P := covered) (i := 117) w117) (join (single (P := covered) (i := 118) w118) (single (P := covered) (i := 119) w119))))))
end PairBits.High.Registry.Fast
