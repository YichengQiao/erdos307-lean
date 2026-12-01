import Erdos307.PairAudit.High.FC015
import Erdos307.PairAudit.High.FC016
import Erdos307.PairAudit.High.FC017
import Erdos307.PairAudit.High.FC018
import Erdos307.PairAudit.High.FC019

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w048 : covered 48 := by
  change Span _ 0 1
  exact (span_of_segment b048_0)
theorem w049 : covered 49 := by
  change Span _ 0 2
  exact (span_of_segment b049_0)
theorem w050 : covered 50 := by
  change Span _ 0 16
  exact (span_of_segment b050_0)
theorem w051 : covered 51 := by
  change Span _ 0 86
  exact (join (join (span_of_segment b051_0) (join (span_of_segment b051_16) (span_of_segment b051_32))) (join (span_of_segment b051_48) (join (span_of_segment b051_64) (span_of_segment b051_80))))
theorem w052 : covered 52 := by
  change Span _ 0 5
  exact (span_of_segment b052_0)
theorem w053 : covered 53 := by
  change Span _ 0 2
  exact (span_of_segment b053_0)
theorem w054 : covered 54 := by
  change Span _ 0 1
  exact (span_of_segment b054_0)
theorem w055 : covered 55 := by
  change Span _ 0 1
  exact (span_of_segment b055_0)
theorem w056 : covered 56 := by
  change Span _ 0 2
  exact (span_of_segment b056_0)
theorem w057 : covered 57 := by
  change Span _ 0 1
  exact (span_of_segment b057_0)
theorem w058 : covered 58 := by
  change Span _ 0 1
  exact (span_of_segment b058_0)
theorem w059 : covered 59 := by
  change Span _ 0 5
  exact (span_of_segment b059_0)
theorem w060 : covered 60 := by
  change Span _ 0 3
  exact (span_of_segment b060_0)
theorem w061 : covered 61 := by
  change Span _ 0 1
  exact (span_of_segment b061_0)
theorem w062 : covered 62 := by
  change Span _ 0 1
  exact (span_of_segment b062_0)
theorem w063 : covered 63 := by
  change Span _ 0 2
  exact (span_of_segment b063_0)
theorem w064 : covered 64 := by
  change Span _ 0 2
  exact (span_of_segment b064_0)
theorem w065 : covered 65 := by
  change Span _ 0 5
  exact (span_of_segment b065_0)
theorem w066 : covered 66 := by
  change Span _ 0 3
  exact (span_of_segment b066_0)
theorem w067 : covered 67 := by
  change Span _ 0 9
  exact (span_of_segment b067_0)
theorem w068 : covered 68 := by
  change Span _ 0 1
  exact (span_of_segment b068_0)
theorem w069 : covered 69 := by
  change Span _ 0 2
  exact (span_of_segment b069_0)
theorem w070 : covered 70 := by
  change Span _ 0 14
  exact (span_of_segment b070_0)
theorem w071 : covered 71 := by
  change Span _ 0 13
  exact (span_of_segment b071_0)
theorem covers048 : Span covered 48 72 := (join (join (join (join (single (P := covered) (i := 48) w048) (join (single (P := covered) (i := 49) w049) (single (P := covered) (i := 50) w050))) (join (single (P := covered) (i := 51) w051) (join (single (P := covered) (i := 52) w052) (single (P := covered) (i := 53) w053)))) (join (join (single (P := covered) (i := 54) w054) (join (single (P := covered) (i := 55) w055) (single (P := covered) (i := 56) w056))) (join (single (P := covered) (i := 57) w057) (join (single (P := covered) (i := 58) w058) (single (P := covered) (i := 59) w059))))) (join (join (join (single (P := covered) (i := 60) w060) (join (single (P := covered) (i := 61) w061) (single (P := covered) (i := 62) w062))) (join (single (P := covered) (i := 63) w063) (join (single (P := covered) (i := 64) w064) (single (P := covered) (i := 65) w065)))) (join (join (single (P := covered) (i := 66) w066) (join (single (P := covered) (i := 67) w067) (single (P := covered) (i := 68) w068))) (join (single (P := covered) (i := 69) w069) (join (single (P := covered) (i := 70) w070) (single (P := covered) (i := 71) w071))))))
end PairBits.High.Registry.Fast
