import Erdos307.PairAudit.High.FC107
import Erdos307.PairAudit.High.FC108
import Erdos307.PairAudit.High.FC109
import Erdos307.PairAudit.High.FC110

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w528 : covered 528 := by
  change Span _ 0 2
  exact (span_of_segment b528_0)
theorem w529 : covered 529 := by
  change Span _ 0 2
  exact (span_of_segment b529_0)
theorem w530 : covered 530 := by
  change Span _ 0 2
  exact (span_of_segment b530_0)
theorem w531 : covered 531 := by
  change Span _ 0 21
  exact (join (span_of_segment b531_0) (span_of_segment b531_16))
theorem w532 : covered 532 := by
  change Span _ 0 10
  exact (span_of_segment b532_0)
theorem w533 : covered 533 := by
  change Span _ 0 14
  exact (span_of_segment b533_0)
theorem w534 : covered 534 := by
  change Span _ 0 2
  exact (span_of_segment b534_0)
theorem w535 : covered 535 := by
  change Span _ 0 9
  exact (span_of_segment b535_0)
theorem w536 : covered 536 := by
  change Span _ 0 2
  exact (span_of_segment b536_0)
theorem w537 : covered 537 := by
  change Span _ 0 4
  exact (span_of_segment b537_0)
theorem w538 : covered 538 := by
  change Span _ 0 1
  exact (span_of_segment b538_0)
theorem w539 : covered 539 := by
  change Span _ 0 2
  exact (span_of_segment b539_0)
theorem w540 : covered 540 := by
  change Span _ 0 4
  exact (span_of_segment b540_0)
theorem w541 : covered 541 := by
  change Span _ 0 1
  exact (span_of_segment b541_0)
theorem w542 : covered 542 := by
  change Span _ 0 1
  exact (span_of_segment b542_0)
theorem w543 : covered 543 := by
  change Span _ 0 1
  exact (span_of_segment b543_0)
theorem w544 : covered 544 := by
  change Span _ 0 2
  exact (span_of_segment b544_0)
theorem w545 : covered 545 := by
  change Span _ 0 1
  exact (span_of_segment b545_0)
theorem w546 : covered 546 := by
  change Span _ 0 12
  exact (span_of_segment b546_0)
theorem w547 : covered 547 := by
  change Span _ 0 3
  exact (span_of_segment b547_0)
theorem w548 : covered 548 := by
  change Span _ 0 1
  exact (span_of_segment b548_0)
theorem w549 : covered 549 := by
  change Span _ 0 3
  exact (span_of_segment b549_0)
theorem w550 : covered 550 := by
  change Span _ 0 2
  exact (span_of_segment b550_0)
theorem w551 : covered 551 := by
  change Span _ 0 4
  exact (span_of_segment b551_0)
theorem covers528 : Span covered 528 552 := (join (join (join (join (single (P := covered) (i := 528) w528) (join (single (P := covered) (i := 529) w529) (single (P := covered) (i := 530) w530))) (join (single (P := covered) (i := 531) w531) (join (single (P := covered) (i := 532) w532) (single (P := covered) (i := 533) w533)))) (join (join (single (P := covered) (i := 534) w534) (join (single (P := covered) (i := 535) w535) (single (P := covered) (i := 536) w536))) (join (single (P := covered) (i := 537) w537) (join (single (P := covered) (i := 538) w538) (single (P := covered) (i := 539) w539))))) (join (join (join (single (P := covered) (i := 540) w540) (join (single (P := covered) (i := 541) w541) (single (P := covered) (i := 542) w542))) (join (single (P := covered) (i := 543) w543) (join (single (P := covered) (i := 544) w544) (single (P := covered) (i := 545) w545)))) (join (join (single (P := covered) (i := 546) w546) (join (single (P := covered) (i := 547) w547) (single (P := covered) (i := 548) w548))) (join (single (P := covered) (i := 549) w549) (join (single (P := covered) (i := 550) w550) (single (P := covered) (i := 551) w551))))))
end PairBits.High.Registry.Fast
