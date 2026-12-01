import Erdos307.PairAudit.High.FC062
import Erdos307.PairAudit.High.FC063
import Erdos307.PairAudit.High.FC064
import Erdos307.PairAudit.High.FC065
import Erdos307.PairAudit.High.FC066

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w336 : covered 336 := by
  change Span _ 0 1
  exact (span_of_segment b336_0)
theorem w337 : covered 337 := by
  change Span _ 0 2
  exact (span_of_segment b337_0)
theorem w338 : covered 338 := by
  change Span _ 0 1
  exact (span_of_segment b338_0)
theorem w339 : covered 339 := by
  change Span _ 0 6
  exact (span_of_segment b339_0)
theorem w340 : covered 340 := by
  change Span _ 0 1
  exact (span_of_segment b340_0)
theorem w341 : covered 341 := by
  change Span _ 0 3
  exact (span_of_segment b341_0)
theorem w342 : covered 342 := by
  change Span _ 0 1
  exact (span_of_segment b342_0)
theorem w343 : covered 343 := by
  change Span _ 0 1
  exact (span_of_segment b343_0)
theorem w344 : covered 344 := by
  change Span _ 0 1
  exact (span_of_segment b344_0)
theorem w345 : covered 345 := by
  change Span _ 0 4
  exact (span_of_segment b345_0)
theorem w346 : covered 346 := by
  change Span _ 0 15
  exact (span_of_segment b346_0)
theorem w347 : covered 347 := by
  change Span _ 0 1
  exact (span_of_segment b347_0)
theorem w348 : covered 348 := by
  change Span _ 0 2
  exact (span_of_segment b348_0)
theorem w349 : covered 349 := by
  change Span _ 0 3
  exact (span_of_segment b349_0)
theorem w350 : covered 350 := by
  change Span _ 0 135
  exact (join (join (join (span_of_segment b350_0) (span_of_segment b350_16)) (join (span_of_segment b350_32) (span_of_segment b350_48))) (join (join (span_of_segment b350_64) (span_of_segment b350_80)) (join (span_of_segment b350_96) (join (span_of_segment b350_112) (span_of_segment b350_128)))))
theorem w351 : covered 351 := by
  change Span _ 0 3
  exact (span_of_segment b351_0)
theorem w352 : covered 352 := by
  change Span _ 0 3
  exact (span_of_segment b352_0)
theorem w353 : covered 353 := by
  change Span _ 0 2
  exact (span_of_segment b353_0)
theorem w354 : covered 354 := by
  change Span _ 0 3
  exact (span_of_segment b354_0)
theorem w355 : covered 355 := by
  change Span _ 0 2
  exact (span_of_segment b355_0)
theorem w356 : covered 356 := by
  change Span _ 0 2
  exact (span_of_segment b356_0)
theorem w357 : covered 357 := by
  change Span _ 0 3
  exact (span_of_segment b357_0)
theorem w358 : covered 358 := by
  change Span _ 0 2
  exact (span_of_segment b358_0)
theorem w359 : covered 359 := by
  change Span _ 0 1
  exact (span_of_segment b359_0)
theorem covers336 : Span covered 336 360 := (join (join (join (join (single (P := covered) (i := 336) w336) (join (single (P := covered) (i := 337) w337) (single (P := covered) (i := 338) w338))) (join (single (P := covered) (i := 339) w339) (join (single (P := covered) (i := 340) w340) (single (P := covered) (i := 341) w341)))) (join (join (single (P := covered) (i := 342) w342) (join (single (P := covered) (i := 343) w343) (single (P := covered) (i := 344) w344))) (join (single (P := covered) (i := 345) w345) (join (single (P := covered) (i := 346) w346) (single (P := covered) (i := 347) w347))))) (join (join (join (single (P := covered) (i := 348) w348) (join (single (P := covered) (i := 349) w349) (single (P := covered) (i := 350) w350))) (join (single (P := covered) (i := 351) w351) (join (single (P := covered) (i := 352) w352) (single (P := covered) (i := 353) w353)))) (join (join (single (P := covered) (i := 354) w354) (join (single (P := covered) (i := 355) w355) (single (P := covered) (i := 356) w356))) (join (single (P := covered) (i := 357) w357) (join (single (P := covered) (i := 358) w358) (single (P := covered) (i := 359) w359))))))
end PairBits.High.Registry.Fast
