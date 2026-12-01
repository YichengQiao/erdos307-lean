import Erdos307.PairAudit.High.FC042
import Erdos307.PairAudit.High.FC043
import Erdos307.PairAudit.High.FC044
import Erdos307.PairAudit.High.FC045
import Erdos307.PairAudit.High.FC046
import Erdos307.PairAudit.High.FC047

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w216 : covered 216 := by
  change Span _ 0 1
  exact (span_of_segment b216_0)
theorem w217 : covered 217 := by
  change Span _ 0 1
  exact (span_of_segment b217_0)
theorem w218 : covered 218 := by
  change Span _ 0 31
  exact (join (span_of_segment b218_0) (span_of_segment b218_16))
theorem w219 : covered 219 := by
  change Span _ 0 4
  exact (span_of_segment b219_0)
theorem w220 : covered 220 := by
  change Span _ 0 4
  exact (span_of_segment b220_0)
theorem w221 : covered 221 := by
  change Span _ 0 2
  exact (span_of_segment b221_0)
theorem w222 : covered 222 := by
  change Span _ 0 29
  exact (join (span_of_segment b222_0) (span_of_segment b222_16))
theorem w223 : covered 223 := by
  change Span _ 0 2
  exact (span_of_segment b223_0)
theorem w224 : covered 224 := by
  change Span _ 0 3
  exact (span_of_segment b224_0)
theorem w225 : covered 225 := by
  change Span _ 0 1
  exact (span_of_segment b225_0)
theorem w226 : covered 226 := by
  change Span _ 0 4
  exact (span_of_segment b226_0)
theorem w227 : covered 227 := by
  change Span _ 0 1
  exact (span_of_segment b227_0)
theorem w228 : covered 228 := by
  change Span _ 0 4
  exact (span_of_segment b228_0)
theorem w229 : covered 229 := by
  change Span _ 0 2
  exact (span_of_segment b229_0)
theorem w230 : covered 230 := by
  change Span _ 0 2
  exact (span_of_segment b230_0)
theorem w231 : covered 231 := by
  change Span _ 0 5
  exact (span_of_segment b231_0)
theorem w232 : covered 232 := by
  change Span _ 0 1
  exact (span_of_segment b232_0)
theorem w233 : covered 233 := by
  change Span _ 0 2
  exact (span_of_segment b233_0)
theorem w234 : covered 234 := by
  change Span _ 0 1
  exact (span_of_segment b234_0)
theorem w235 : covered 235 := by
  change Span _ 0 1
  exact (span_of_segment b235_0)
theorem w236 : covered 236 := by
  change Span _ 0 1
  exact (span_of_segment b236_0)
theorem w237 : covered 237 := by
  change Span _ 0 1
  exact (span_of_segment b237_0)
theorem w238 : covered 238 := by
  change Span _ 0 1
  exact (span_of_segment b238_0)
theorem w239 : covered 239 := by
  change Span _ 0 81
  exact (join (join (span_of_segment b239_0) (join (span_of_segment b239_16) (span_of_segment b239_32))) (join (span_of_segment b239_48) (join (span_of_segment b239_64) (span_of_segment b239_80))))
theorem covers216 : Span covered 216 240 := (join (join (join (join (single (P := covered) (i := 216) w216) (join (single (P := covered) (i := 217) w217) (single (P := covered) (i := 218) w218))) (join (single (P := covered) (i := 219) w219) (join (single (P := covered) (i := 220) w220) (single (P := covered) (i := 221) w221)))) (join (join (single (P := covered) (i := 222) w222) (join (single (P := covered) (i := 223) w223) (single (P := covered) (i := 224) w224))) (join (single (P := covered) (i := 225) w225) (join (single (P := covered) (i := 226) w226) (single (P := covered) (i := 227) w227))))) (join (join (join (single (P := covered) (i := 228) w228) (join (single (P := covered) (i := 229) w229) (single (P := covered) (i := 230) w230))) (join (single (P := covered) (i := 231) w231) (join (single (P := covered) (i := 232) w232) (single (P := covered) (i := 233) w233)))) (join (join (single (P := covered) (i := 234) w234) (join (single (P := covered) (i := 235) w235) (single (P := covered) (i := 236) w236))) (join (single (P := covered) (i := 237) w237) (join (single (P := covered) (i := 238) w238) (single (P := covered) (i := 239) w239))))))
end PairBits.High.Registry.Fast
