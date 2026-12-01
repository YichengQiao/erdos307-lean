import Erdos307.PairAudit.High.FC047
import Erdos307.PairAudit.High.FC048
import Erdos307.PairAudit.High.FC049
import Erdos307.PairAudit.High.FC050
import Erdos307.PairAudit.High.FC051

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w240 : covered 240 := by
  change Span _ 0 2
  exact (span_of_segment b240_0)
theorem w241 : covered 241 := by
  change Span _ 0 60
  exact (join (join (span_of_segment b241_0) (span_of_segment b241_16)) (join (span_of_segment b241_32) (span_of_segment b241_48)))
theorem w242 : covered 242 := by
  change Span _ 0 3
  exact (span_of_segment b242_0)
theorem w243 : covered 243 := by
  change Span _ 0 6
  exact (span_of_segment b243_0)
theorem w244 : covered 244 := by
  change Span _ 0 2
  exact (span_of_segment b244_0)
theorem w245 : covered 245 := by
  change Span _ 0 2
  exact (span_of_segment b245_0)
theorem w246 : covered 246 := by
  change Span _ 0 54
  exact (join (join (span_of_segment b246_0) (span_of_segment b246_16)) (join (span_of_segment b246_32) (span_of_segment b246_48)))
theorem w247 : covered 247 := by
  change Span _ 0 2
  exact (span_of_segment b247_0)
theorem w248 : covered 248 := by
  change Span _ 0 1
  exact (span_of_segment b248_0)
theorem w249 : covered 249 := by
  change Span _ 0 1
  exact (span_of_segment b249_0)
theorem w250 : covered 250 := by
  change Span _ 0 1
  exact (span_of_segment b250_0)
theorem w251 : covered 251 := by
  change Span _ 0 1
  exact (span_of_segment b251_0)
theorem w252 : covered 252 := by
  change Span _ 0 2
  exact (span_of_segment b252_0)
theorem w253 : covered 253 := by
  change Span _ 0 5
  exact (span_of_segment b253_0)
theorem w254 : covered 254 := by
  change Span _ 0 1
  exact (span_of_segment b254_0)
theorem w255 : covered 255 := by
  change Span _ 0 10
  exact (span_of_segment b255_0)
theorem w256 : covered 256 := by
  change Span _ 0 2
  exact (span_of_segment b256_0)
theorem w257 : covered 257 := by
  change Span _ 0 8
  exact (span_of_segment b257_0)
theorem w258 : covered 258 := by
  change Span _ 0 2
  exact (span_of_segment b258_0)
theorem w259 : covered 259 := by
  change Span _ 0 1
  exact (span_of_segment b259_0)
theorem w260 : covered 260 := by
  change Span _ 0 1
  exact (span_of_segment b260_0)
theorem w261 : covered 261 := by
  change Span _ 0 3
  exact (span_of_segment b261_0)
theorem w262 : covered 262 := by
  change Span _ 0 8
  exact (span_of_segment b262_0)
theorem w263 : covered 263 := by
  change Span _ 0 1
  exact (span_of_segment b263_0)
theorem covers240 : Span covered 240 264 := (join (join (join (join (single (P := covered) (i := 240) w240) (join (single (P := covered) (i := 241) w241) (single (P := covered) (i := 242) w242))) (join (single (P := covered) (i := 243) w243) (join (single (P := covered) (i := 244) w244) (single (P := covered) (i := 245) w245)))) (join (join (single (P := covered) (i := 246) w246) (join (single (P := covered) (i := 247) w247) (single (P := covered) (i := 248) w248))) (join (single (P := covered) (i := 249) w249) (join (single (P := covered) (i := 250) w250) (single (P := covered) (i := 251) w251))))) (join (join (join (single (P := covered) (i := 252) w252) (join (single (P := covered) (i := 253) w253) (single (P := covered) (i := 254) w254))) (join (single (P := covered) (i := 255) w255) (join (single (P := covered) (i := 256) w256) (single (P := covered) (i := 257) w257)))) (join (join (single (P := covered) (i := 258) w258) (join (single (P := covered) (i := 259) w259) (single (P := covered) (i := 260) w260))) (join (single (P := covered) (i := 261) w261) (join (single (P := covered) (i := 262) w262) (single (P := covered) (i := 263) w263))))))
end PairBits.High.Registry.Fast
