import Erdos307.PairAudit.High.FC039
import Erdos307.PairAudit.High.FC040
import Erdos307.PairAudit.High.FC041
import Erdos307.PairAudit.High.FC042

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w192 : covered 192 := by
  change Span _ 0 2
  exact (span_of_segment b192_0)
theorem w193 : covered 193 := by
  change Span _ 0 1
  exact (span_of_segment b193_0)
theorem w194 : covered 194 := by
  change Span _ 0 58
  exact (join (join (span_of_segment b194_0) (span_of_segment b194_16)) (join (span_of_segment b194_32) (span_of_segment b194_48)))
theorem w195 : covered 195 := by
  change Span _ 0 2
  exact (span_of_segment b195_0)
theorem w196 : covered 196 := by
  change Span _ 0 4
  exact (span_of_segment b196_0)
theorem w197 : covered 197 := by
  change Span _ 0 1
  exact (span_of_segment b197_0)
theorem w198 : covered 198 := by
  change Span _ 0 6
  exact (span_of_segment b198_0)
theorem w199 : covered 199 := by
  change Span _ 0 1
  exact (span_of_segment b199_0)
theorem w200 : covered 200 := by
  change Span _ 0 14
  exact (span_of_segment b200_0)
theorem w201 : covered 201 := by
  change Span _ 0 4
  exact (span_of_segment b201_0)
theorem w202 : covered 202 := by
  change Span _ 0 3
  exact (span_of_segment b202_0)
theorem w203 : covered 203 := by
  change Span _ 0 9
  exact (span_of_segment b203_0)
theorem w204 : covered 204 := by
  change Span _ 0 3
  exact (span_of_segment b204_0)
theorem w205 : covered 205 := by
  change Span _ 0 2
  exact (span_of_segment b205_0)
theorem w206 : covered 206 := by
  change Span _ 0 9
  exact (span_of_segment b206_0)
theorem w207 : covered 207 := by
  change Span _ 0 1
  exact (span_of_segment b207_0)
theorem w208 : covered 208 := by
  change Span _ 0 1
  exact (span_of_segment b208_0)
theorem w209 : covered 209 := by
  change Span _ 0 1
  exact (span_of_segment b209_0)
theorem w210 : covered 210 := by
  change Span _ 0 1
  exact (span_of_segment b210_0)
theorem w211 : covered 211 := by
  change Span _ 0 3
  exact (span_of_segment b211_0)
theorem w212 : covered 212 := by
  change Span _ 0 2
  exact (span_of_segment b212_0)
theorem w213 : covered 213 := by
  change Span _ 0 4
  exact (span_of_segment b213_0)
theorem w214 : covered 214 := by
  change Span _ 0 4
  exact (span_of_segment b214_0)
theorem w215 : covered 215 := by
  change Span _ 0 1
  exact (span_of_segment b215_0)
theorem covers192 : Span covered 192 216 := (join (join (join (join (single (P := covered) (i := 192) w192) (join (single (P := covered) (i := 193) w193) (single (P := covered) (i := 194) w194))) (join (single (P := covered) (i := 195) w195) (join (single (P := covered) (i := 196) w196) (single (P := covered) (i := 197) w197)))) (join (join (single (P := covered) (i := 198) w198) (join (single (P := covered) (i := 199) w199) (single (P := covered) (i := 200) w200))) (join (single (P := covered) (i := 201) w201) (join (single (P := covered) (i := 202) w202) (single (P := covered) (i := 203) w203))))) (join (join (join (single (P := covered) (i := 204) w204) (join (single (P := covered) (i := 205) w205) (single (P := covered) (i := 206) w206))) (join (single (P := covered) (i := 207) w207) (join (single (P := covered) (i := 208) w208) (single (P := covered) (i := 209) w209)))) (join (join (single (P := covered) (i := 210) w210) (join (single (P := covered) (i := 211) w211) (single (P := covered) (i := 212) w212))) (join (single (P := covered) (i := 213) w213) (join (single (P := covered) (i := 214) w214) (single (P := covered) (i := 215) w215))))))
end PairBits.High.Registry.Fast
