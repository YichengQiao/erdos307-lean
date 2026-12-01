import Erdos307.PairAudit.High.FC059
import Erdos307.PairAudit.High.FC060
import Erdos307.PairAudit.High.FC061
import Erdos307.PairAudit.High.FC062

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w312 : covered 312 := by
  change Span _ 0 1
  exact (span_of_segment b312_0)
theorem w313 : covered 313 := by
  change Span _ 0 1
  exact (span_of_segment b313_0)
theorem w314 : covered 314 := by
  change Span _ 0 17
  exact (join (span_of_segment b314_0) (span_of_segment b314_16))
theorem w315 : covered 315 := by
  change Span _ 0 2
  exact (span_of_segment b315_0)
theorem w316 : covered 316 := by
  change Span _ 0 3
  exact (span_of_segment b316_0)
theorem w317 : covered 317 := by
  change Span _ 0 5
  exact (span_of_segment b317_0)
theorem w318 : covered 318 := by
  change Span _ 0 11
  exact (span_of_segment b318_0)
theorem w319 : covered 319 := by
  change Span _ 0 3
  exact (span_of_segment b319_0)
theorem w320 : covered 320 := by
  change Span _ 0 1
  exact (span_of_segment b320_0)
theorem w321 : covered 321 := by
  change Span _ 0 1
  exact (span_of_segment b321_0)
theorem w322 : covered 322 := by
  change Span _ 0 2
  exact (span_of_segment b322_0)
theorem w323 : covered 323 := by
  change Span _ 0 1
  exact (span_of_segment b323_0)
theorem w324 : covered 324 := by
  change Span _ 0 1
  exact (span_of_segment b324_0)
theorem w325 : covered 325 := by
  change Span _ 0 16
  exact (span_of_segment b325_0)
theorem w326 : covered 326 := by
  change Span _ 0 10
  exact (span_of_segment b326_0)
theorem w327 : covered 327 := by
  change Span _ 0 8
  exact (span_of_segment b327_0)
theorem w328 : covered 328 := by
  change Span _ 0 1
  exact (span_of_segment b328_0)
theorem w329 : covered 329 := by
  change Span _ 0 1
  exact (span_of_segment b329_0)
theorem w330 : covered 330 := by
  change Span _ 0 5
  exact (span_of_segment b330_0)
theorem w331 : covered 331 := by
  change Span _ 0 3
  exact (span_of_segment b331_0)
theorem w332 : covered 332 := by
  change Span _ 0 5
  exact (span_of_segment b332_0)
theorem w333 : covered 333 := by
  change Span _ 0 1
  exact (span_of_segment b333_0)
theorem w334 : covered 334 := by
  change Span _ 0 1
  exact (span_of_segment b334_0)
theorem w335 : covered 335 := by
  change Span _ 0 1
  exact (span_of_segment b335_0)
theorem covers312 : Span covered 312 336 := (join (join (join (join (single (P := covered) (i := 312) w312) (join (single (P := covered) (i := 313) w313) (single (P := covered) (i := 314) w314))) (join (single (P := covered) (i := 315) w315) (join (single (P := covered) (i := 316) w316) (single (P := covered) (i := 317) w317)))) (join (join (single (P := covered) (i := 318) w318) (join (single (P := covered) (i := 319) w319) (single (P := covered) (i := 320) w320))) (join (single (P := covered) (i := 321) w321) (join (single (P := covered) (i := 322) w322) (single (P := covered) (i := 323) w323))))) (join (join (join (single (P := covered) (i := 324) w324) (join (single (P := covered) (i := 325) w325) (single (P := covered) (i := 326) w326))) (join (single (P := covered) (i := 327) w327) (join (single (P := covered) (i := 328) w328) (single (P := covered) (i := 329) w329)))) (join (join (single (P := covered) (i := 330) w330) (join (single (P := covered) (i := 331) w331) (single (P := covered) (i := 332) w332))) (join (single (P := covered) (i := 333) w333) (join (single (P := covered) (i := 334) w334) (single (P := covered) (i := 335) w335))))))
end PairBits.High.Registry.Fast
