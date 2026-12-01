import Erdos307.PairAudit.High.FC102
import Erdos307.PairAudit.High.FC103
import Erdos307.PairAudit.High.FC104
import Erdos307.PairAudit.High.FC105

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w480 : covered 480 := by
  change Span _ 0 10
  exact (span_of_segment b480_0)
theorem w481 : covered 481 := by
  change Span _ 0 17
  exact (join (span_of_segment b481_0) (span_of_segment b481_16))
theorem w482 : covered 482 := by
  change Span _ 0 2
  exact (span_of_segment b482_0)
theorem w483 : covered 483 := by
  change Span _ 0 1
  exact (span_of_segment b483_0)
theorem w484 : covered 484 := by
  change Span _ 0 5
  exact (span_of_segment b484_0)
theorem w485 : covered 485 := by
  change Span _ 0 1
  exact (span_of_segment b485_0)
theorem w486 : covered 486 := by
  change Span _ 0 21
  exact (join (span_of_segment b486_0) (span_of_segment b486_16))
theorem w487 : covered 487 := by
  change Span _ 0 3
  exact (span_of_segment b487_0)
theorem w488 : covered 488 := by
  change Span _ 0 1
  exact (span_of_segment b488_0)
theorem w489 : covered 489 := by
  change Span _ 0 8
  exact (span_of_segment b489_0)
theorem w490 : covered 490 := by
  change Span _ 0 1
  exact (span_of_segment b490_0)
theorem w491 : covered 491 := by
  change Span _ 0 5
  exact (span_of_segment b491_0)
theorem w492 : covered 492 := by
  change Span _ 0 2
  exact (span_of_segment b492_0)
theorem w493 : covered 493 := by
  change Span _ 0 5
  exact (span_of_segment b493_0)
theorem w494 : covered 494 := by
  change Span _ 0 1
  exact (span_of_segment b494_0)
theorem w495 : covered 495 := by
  change Span _ 0 7
  exact (span_of_segment b495_0)
theorem w496 : covered 496 := by
  change Span _ 0 1
  exact (span_of_segment b496_0)
theorem w497 : covered 497 := by
  change Span _ 0 3
  exact (span_of_segment b497_0)
theorem w498 : covered 498 := by
  change Span _ 0 14
  exact (span_of_segment b498_0)
theorem w499 : covered 499 := by
  change Span _ 0 1
  exact (span_of_segment b499_0)
theorem w500 : covered 500 := by
  change Span _ 0 1
  exact (span_of_segment b500_0)
theorem w501 : covered 501 := by
  change Span _ 0 1
  exact (span_of_segment b501_0)
theorem w502 : covered 502 := by
  change Span _ 0 3
  exact (span_of_segment b502_0)
theorem w503 : covered 503 := by
  change Span _ 0 1
  exact (span_of_segment b503_0)
theorem covers480 : Span covered 480 504 := (join (join (join (join (single (P := covered) (i := 480) w480) (join (single (P := covered) (i := 481) w481) (single (P := covered) (i := 482) w482))) (join (single (P := covered) (i := 483) w483) (join (single (P := covered) (i := 484) w484) (single (P := covered) (i := 485) w485)))) (join (join (single (P := covered) (i := 486) w486) (join (single (P := covered) (i := 487) w487) (single (P := covered) (i := 488) w488))) (join (single (P := covered) (i := 489) w489) (join (single (P := covered) (i := 490) w490) (single (P := covered) (i := 491) w491))))) (join (join (join (single (P := covered) (i := 492) w492) (join (single (P := covered) (i := 493) w493) (single (P := covered) (i := 494) w494))) (join (single (P := covered) (i := 495) w495) (join (single (P := covered) (i := 496) w496) (single (P := covered) (i := 497) w497)))) (join (join (single (P := covered) (i := 498) w498) (join (single (P := covered) (i := 499) w499) (single (P := covered) (i := 500) w500))) (join (single (P := covered) (i := 501) w501) (join (single (P := covered) (i := 502) w502) (single (P := covered) (i := 503) w503))))))
end PairBits.High.Registry.Fast
