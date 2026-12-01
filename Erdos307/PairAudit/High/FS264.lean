import Erdos307.PairAudit.High.FC051
import Erdos307.PairAudit.High.FC052
import Erdos307.PairAudit.High.FC053

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w264 : covered 264 := by
  change Span _ 0 11
  exact (span_of_segment b264_0)
theorem w265 : covered 265 := by
  change Span _ 0 2
  exact (span_of_segment b265_0)
theorem w266 : covered 266 := by
  change Span _ 0 7
  exact (span_of_segment b266_0)
theorem w267 : covered 267 := by
  change Span _ 0 1
  exact (span_of_segment b267_0)
theorem w268 : covered 268 := by
  change Span _ 0 1
  exact (span_of_segment b268_0)
theorem w269 : covered 269 := by
  change Span _ 0 2
  exact (span_of_segment b269_0)
theorem w270 : covered 270 := by
  change Span _ 0 2
  exact (span_of_segment b270_0)
theorem w271 : covered 271 := by
  change Span _ 0 7
  exact (span_of_segment b271_0)
theorem w272 : covered 272 := by
  change Span _ 0 1
  exact (span_of_segment b272_0)
theorem w273 : covered 273 := by
  change Span _ 0 5
  exact (span_of_segment b273_0)
theorem w274 : covered 274 := by
  change Span _ 0 1
  exact (span_of_segment b274_0)
theorem w275 : covered 275 := by
  change Span _ 0 3
  exact (span_of_segment b275_0)
theorem w276 : covered 276 := by
  change Span _ 0 3
  exact (span_of_segment b276_0)
theorem w277 : covered 277 := by
  change Span _ 0 1
  exact (span_of_segment b277_0)
theorem w278 : covered 278 := by
  change Span _ 0 36
  exact (join (span_of_segment b278_0) (join (span_of_segment b278_16) (span_of_segment b278_32)))
theorem w279 : covered 279 := by
  change Span _ 0 5
  exact (span_of_segment b279_0)
theorem w280 : covered 280 := by
  change Span _ 0 1
  exact (span_of_segment b280_0)
theorem w281 : covered 281 := by
  change Span _ 0 1
  exact (span_of_segment b281_0)
theorem w282 : covered 282 := by
  change Span _ 0 5
  exact (span_of_segment b282_0)
theorem w283 : covered 283 := by
  change Span _ 0 1
  exact (span_of_segment b283_0)
theorem w284 : covered 284 := by
  change Span _ 0 2
  exact (span_of_segment b284_0)
theorem w285 : covered 285 := by
  change Span _ 0 6
  exact (span_of_segment b285_0)
theorem w286 : covered 286 := by
  change Span _ 0 15
  exact (span_of_segment b286_0)
theorem w287 : covered 287 := by
  change Span _ 0 3
  exact (span_of_segment b287_0)
theorem covers264 : Span covered 264 288 := (join (join (join (join (single (P := covered) (i := 264) w264) (join (single (P := covered) (i := 265) w265) (single (P := covered) (i := 266) w266))) (join (single (P := covered) (i := 267) w267) (join (single (P := covered) (i := 268) w268) (single (P := covered) (i := 269) w269)))) (join (join (single (P := covered) (i := 270) w270) (join (single (P := covered) (i := 271) w271) (single (P := covered) (i := 272) w272))) (join (single (P := covered) (i := 273) w273) (join (single (P := covered) (i := 274) w274) (single (P := covered) (i := 275) w275))))) (join (join (join (single (P := covered) (i := 276) w276) (join (single (P := covered) (i := 277) w277) (single (P := covered) (i := 278) w278))) (join (single (P := covered) (i := 279) w279) (join (single (P := covered) (i := 280) w280) (single (P := covered) (i := 281) w281)))) (join (join (single (P := covered) (i := 282) w282) (join (single (P := covered) (i := 283) w283) (single (P := covered) (i := 284) w284))) (join (single (P := covered) (i := 285) w285) (join (single (P := covered) (i := 286) w286) (single (P := covered) (i := 287) w287))))))
end PairBits.High.Registry.Fast
