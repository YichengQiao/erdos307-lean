import Erdos307.PairAudit.High.FC105
import Erdos307.PairAudit.High.FC106
import Erdos307.PairAudit.High.FC107

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w504 : covered 504 := by
  change Span _ 0 2
  exact (span_of_segment b504_0)
theorem w505 : covered 505 := by
  change Span _ 0 9
  exact (span_of_segment b505_0)
theorem w506 : covered 506 := by
  change Span _ 0 1
  exact (span_of_segment b506_0)
theorem w507 : covered 507 := by
  change Span _ 0 3
  exact (span_of_segment b507_0)
theorem w508 : covered 508 := by
  change Span _ 0 1
  exact (span_of_segment b508_0)
theorem w509 : covered 509 := by
  change Span _ 0 1
  exact (span_of_segment b509_0)
theorem w510 : covered 510 := by
  change Span _ 0 2
  exact (span_of_segment b510_0)
theorem w511 : covered 511 := by
  change Span _ 0 1
  exact (span_of_segment b511_0)
theorem w512 : covered 512 := by
  change Span _ 0 2
  exact (span_of_segment b512_0)
theorem w513 : covered 513 := by
  change Span _ 0 2
  exact (span_of_segment b513_0)
theorem w514 : covered 514 := by
  change Span _ 0 3
  exact (span_of_segment b514_0)
theorem w515 : covered 515 := by
  change Span _ 0 7
  exact (span_of_segment b515_0)
theorem w516 : covered 516 := by
  change Span _ 0 1
  exact (span_of_segment b516_0)
theorem w517 : covered 517 := by
  change Span _ 0 37
  exact (join (span_of_segment b517_0) (join (span_of_segment b517_16) (span_of_segment b517_32)))
theorem w518 : covered 518 := by
  change Span _ 0 10
  exact (span_of_segment b518_0)
theorem w519 : covered 519 := by
  change Span _ 0 1
  exact (span_of_segment b519_0)
theorem w520 : covered 520 := by
  change Span _ 0 15
  exact (span_of_segment b520_0)
theorem w521 : covered 521 := by
  change Span _ 0 3
  exact (span_of_segment b521_0)
theorem w522 : covered 522 := by
  change Span _ 0 3
  exact (span_of_segment b522_0)
theorem w523 : covered 523 := by
  change Span _ 0 1
  exact (span_of_segment b523_0)
theorem w524 : covered 524 := by
  change Span _ 0 2
  exact (span_of_segment b524_0)
theorem w525 : covered 525 := by
  change Span _ 0 6
  exact (span_of_segment b525_0)
theorem w526 : covered 526 := by
  change Span _ 0 1
  exact (span_of_segment b526_0)
theorem w527 : covered 527 := by
  change Span _ 0 1
  exact (span_of_segment b527_0)
theorem covers504 : Span covered 504 528 := (join (join (join (join (single (P := covered) (i := 504) w504) (join (single (P := covered) (i := 505) w505) (single (P := covered) (i := 506) w506))) (join (single (P := covered) (i := 507) w507) (join (single (P := covered) (i := 508) w508) (single (P := covered) (i := 509) w509)))) (join (join (single (P := covered) (i := 510) w510) (join (single (P := covered) (i := 511) w511) (single (P := covered) (i := 512) w512))) (join (single (P := covered) (i := 513) w513) (join (single (P := covered) (i := 514) w514) (single (P := covered) (i := 515) w515))))) (join (join (join (single (P := covered) (i := 516) w516) (join (single (P := covered) (i := 517) w517) (single (P := covered) (i := 518) w518))) (join (single (P := covered) (i := 519) w519) (join (single (P := covered) (i := 520) w520) (single (P := covered) (i := 521) w521)))) (join (join (single (P := covered) (i := 522) w522) (join (single (P := covered) (i := 523) w523) (single (P := covered) (i := 524) w524))) (join (single (P := covered) (i := 525) w525) (join (single (P := covered) (i := 526) w526) (single (P := covered) (i := 527) w527))))))
end PairBits.High.Registry.Fast
