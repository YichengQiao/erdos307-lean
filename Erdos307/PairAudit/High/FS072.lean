import Erdos307.PairAudit.High.FC019
import Erdos307.PairAudit.High.FC020
import Erdos307.PairAudit.High.FC021
import Erdos307.PairAudit.High.FC022

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w072 : covered 72 := by
  change Span _ 0 1
  exact (span_of_segment b072_0)
theorem w073 : covered 73 := by
  change Span _ 0 10
  exact (span_of_segment b073_0)
theorem w074 : covered 74 := by
  change Span _ 0 1
  exact (span_of_segment b074_0)
theorem w075 : covered 75 := by
  change Span _ 0 3
  exact (span_of_segment b075_0)
theorem w076 : covered 76 := by
  change Span _ 0 3
  exact (span_of_segment b076_0)
theorem w077 : covered 77 := by
  change Span _ 0 2
  exact (span_of_segment b077_0)
theorem w078 : covered 78 := by
  change Span _ 0 1
  exact (span_of_segment b078_0)
theorem w079 : covered 79 := by
  change Span _ 0 2
  exact (span_of_segment b079_0)
theorem w080 : covered 80 := by
  change Span _ 0 2
  exact (span_of_segment b080_0)
theorem w081 : covered 81 := by
  change Span _ 0 1
  exact (span_of_segment b081_0)
theorem w082 : covered 82 := by
  change Span _ 0 1
  exact (span_of_segment b082_0)
theorem w083 : covered 83 := by
  change Span _ 0 13
  exact (span_of_segment b083_0)
theorem w084 : covered 84 := by
  change Span _ 0 6
  exact (span_of_segment b084_0)
theorem w085 : covered 85 := by
  change Span _ 0 1
  exact (span_of_segment b085_0)
theorem w086 : covered 86 := by
  change Span _ 0 1
  exact (span_of_segment b086_0)
theorem w087 : covered 87 := by
  change Span _ 0 1
  exact (span_of_segment b087_0)
theorem w088 : covered 88 := by
  change Span _ 0 5
  exact (span_of_segment b088_0)
theorem w089 : covered 89 := by
  change Span _ 0 1
  exact (span_of_segment b089_0)
theorem w090 : covered 90 := by
  change Span _ 0 2
  exact (span_of_segment b090_0)
theorem w091 : covered 91 := by
  change Span _ 0 65
  exact (join (join (span_of_segment b091_0) (span_of_segment b091_16)) (join (span_of_segment b091_32) (join (span_of_segment b091_48) (span_of_segment b091_64))))
theorem w092 : covered 92 := by
  change Span _ 0 1
  exact (span_of_segment b092_0)
theorem w093 : covered 93 := by
  change Span _ 0 1
  exact (span_of_segment b093_0)
theorem w094 : covered 94 := by
  change Span _ 0 1
  exact (span_of_segment b094_0)
theorem w095 : covered 95 := by
  change Span _ 0 1
  exact (span_of_segment b095_0)
theorem covers072 : Span covered 72 96 := (join (join (join (join (single (P := covered) (i := 72) w072) (join (single (P := covered) (i := 73) w073) (single (P := covered) (i := 74) w074))) (join (single (P := covered) (i := 75) w075) (join (single (P := covered) (i := 76) w076) (single (P := covered) (i := 77) w077)))) (join (join (single (P := covered) (i := 78) w078) (join (single (P := covered) (i := 79) w079) (single (P := covered) (i := 80) w080))) (join (single (P := covered) (i := 81) w081) (join (single (P := covered) (i := 82) w082) (single (P := covered) (i := 83) w083))))) (join (join (join (single (P := covered) (i := 84) w084) (join (single (P := covered) (i := 85) w085) (single (P := covered) (i := 86) w086))) (join (single (P := covered) (i := 87) w087) (join (single (P := covered) (i := 88) w088) (single (P := covered) (i := 89) w089)))) (join (join (single (P := covered) (i := 90) w090) (join (single (P := covered) (i := 91) w091) (single (P := covered) (i := 92) w092))) (join (single (P := covered) (i := 93) w093) (join (single (P := covered) (i := 94) w094) (single (P := covered) (i := 95) w095))))))
end PairBits.High.Registry.Fast
