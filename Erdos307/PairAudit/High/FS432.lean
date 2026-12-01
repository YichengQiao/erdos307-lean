import Erdos307.PairAudit.High.FC084
import Erdos307.PairAudit.High.FC085
import Erdos307.PairAudit.High.FC086
import Erdos307.PairAudit.High.FC087

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w432 : covered 432 := by
  change Span _ 0 4
  exact (span_of_segment b432_0)
theorem w433 : covered 433 := by
  change Span _ 0 1
  exact (span_of_segment b433_0)
theorem w434 : covered 434 := by
  change Span _ 0 52
  exact (join (join (span_of_segment b434_0) (span_of_segment b434_16)) (join (span_of_segment b434_32) (span_of_segment b434_48)))
theorem w435 : covered 435 := by
  change Span _ 0 4
  exact (span_of_segment b435_0)
theorem w436 : covered 436 := by
  change Span _ 0 3
  exact (span_of_segment b436_0)
theorem w437 : covered 437 := by
  change Span _ 0 1
  exact (span_of_segment b437_0)
theorem w438 : covered 438 := by
  change Span _ 0 1
  exact (span_of_segment b438_0)
theorem w439 : covered 439 := by
  change Span _ 0 3
  exact (span_of_segment b439_0)
theorem w440 : covered 440 := by
  change Span _ 0 4
  exact (span_of_segment b440_0)
theorem w441 : covered 441 := by
  change Span _ 0 6
  exact (span_of_segment b441_0)
theorem w442 : covered 442 := by
  change Span _ 0 8
  exact (span_of_segment b442_0)
theorem w443 : covered 443 := by
  change Span _ 0 4
  exact (span_of_segment b443_0)
theorem w444 : covered 444 := by
  change Span _ 0 2
  exact (span_of_segment b444_0)
theorem w445 : covered 445 := by
  change Span _ 0 4
  exact (span_of_segment b445_0)
theorem w446 : covered 446 := by
  change Span _ 0 1
  exact (span_of_segment b446_0)
theorem w447 : covered 447 := by
  change Span _ 0 4
  exact (span_of_segment b447_0)
theorem w448 : covered 448 := by
  change Span _ 0 3
  exact (span_of_segment b448_0)
theorem w449 : covered 449 := by
  change Span _ 0 1
  exact (span_of_segment b449_0)
theorem w450 : covered 450 := by
  change Span _ 0 1
  exact (span_of_segment b450_0)
theorem w451 : covered 451 := by
  change Span _ 0 14
  exact (span_of_segment b451_0)
theorem w452 : covered 452 := by
  change Span _ 0 1
  exact (span_of_segment b452_0)
theorem w453 : covered 453 := by
  change Span _ 0 1
  exact (span_of_segment b453_0)
theorem w454 : covered 454 := by
  change Span _ 0 3
  exact (span_of_segment b454_0)
theorem w455 : covered 455 := by
  change Span _ 0 1
  exact (span_of_segment b455_0)
theorem covers432 : Span covered 432 456 := (join (join (join (join (single (P := covered) (i := 432) w432) (join (single (P := covered) (i := 433) w433) (single (P := covered) (i := 434) w434))) (join (single (P := covered) (i := 435) w435) (join (single (P := covered) (i := 436) w436) (single (P := covered) (i := 437) w437)))) (join (join (single (P := covered) (i := 438) w438) (join (single (P := covered) (i := 439) w439) (single (P := covered) (i := 440) w440))) (join (single (P := covered) (i := 441) w441) (join (single (P := covered) (i := 442) w442) (single (P := covered) (i := 443) w443))))) (join (join (join (single (P := covered) (i := 444) w444) (join (single (P := covered) (i := 445) w445) (single (P := covered) (i := 446) w446))) (join (single (P := covered) (i := 447) w447) (join (single (P := covered) (i := 448) w448) (single (P := covered) (i := 449) w449)))) (join (join (single (P := covered) (i := 450) w450) (join (single (P := covered) (i := 451) w451) (single (P := covered) (i := 452) w452))) (join (single (P := covered) (i := 453) w453) (join (single (P := covered) (i := 454) w454) (single (P := covered) (i := 455) w455))))))
end PairBits.High.Registry.Fast
