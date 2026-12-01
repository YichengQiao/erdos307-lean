import Erdos307.PairAudit.High.FC083
import Erdos307.PairAudit.High.FC084

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w408 : covered 408 := by
  change Span _ 0 2
  exact (span_of_segment b408_0)
theorem w409 : covered 409 := by
  change Span _ 0 1
  exact (span_of_segment b409_0)
theorem w410 : covered 410 := by
  change Span _ 0 2
  exact (span_of_segment b410_0)
theorem w411 : covered 411 := by
  change Span _ 0 1
  exact (span_of_segment b411_0)
theorem w412 : covered 412 := by
  change Span _ 0 1
  exact (span_of_segment b412_0)
theorem w413 : covered 413 := by
  change Span _ 0 1
  exact (span_of_segment b413_0)
theorem w414 : covered 414 := by
  change Span _ 0 2
  exact (span_of_segment b414_0)
theorem w415 : covered 415 := by
  change Span _ 0 5
  exact (span_of_segment b415_0)
theorem w416 : covered 416 := by
  change Span _ 0 1
  exact (span_of_segment b416_0)
theorem w417 : covered 417 := by
  change Span _ 0 2
  exact (span_of_segment b417_0)
theorem w418 : covered 418 := by
  change Span _ 0 1
  exact (span_of_segment b418_0)
theorem w419 : covered 419 := by
  change Span _ 0 1
  exact (span_of_segment b419_0)
theorem w420 : covered 420 := by
  change Span _ 0 3
  exact (span_of_segment b420_0)
theorem w421 : covered 421 := by
  change Span _ 0 2
  exact (span_of_segment b421_0)
theorem w422 : covered 422 := by
  change Span _ 0 3
  exact (span_of_segment b422_0)
theorem w423 : covered 423 := by
  change Span _ 0 1
  exact (span_of_segment b423_0)
theorem w424 : covered 424 := by
  change Span _ 0 1
  exact (span_of_segment b424_0)
theorem w425 : covered 425 := by
  change Span _ 0 8
  exact (span_of_segment b425_0)
theorem w426 : covered 426 := by
  change Span _ 0 1
  exact (span_of_segment b426_0)
theorem w427 : covered 427 := by
  change Span _ 0 1
  exact (span_of_segment b427_0)
theorem w428 : covered 428 := by
  change Span _ 0 2
  exact (span_of_segment b428_0)
theorem w429 : covered 429 := by
  change Span _ 0 1
  exact (span_of_segment b429_0)
theorem w430 : covered 430 := by
  change Span _ 0 2
  exact (span_of_segment b430_0)
theorem w431 : covered 431 := by
  change Span _ 0 2
  exact (span_of_segment b431_0)
theorem covers408 : Span covered 408 432 := (join (join (join (join (single (P := covered) (i := 408) w408) (join (single (P := covered) (i := 409) w409) (single (P := covered) (i := 410) w410))) (join (single (P := covered) (i := 411) w411) (join (single (P := covered) (i := 412) w412) (single (P := covered) (i := 413) w413)))) (join (join (single (P := covered) (i := 414) w414) (join (single (P := covered) (i := 415) w415) (single (P := covered) (i := 416) w416))) (join (single (P := covered) (i := 417) w417) (join (single (P := covered) (i := 418) w418) (single (P := covered) (i := 419) w419))))) (join (join (join (single (P := covered) (i := 420) w420) (join (single (P := covered) (i := 421) w421) (single (P := covered) (i := 422) w422))) (join (single (P := covered) (i := 423) w423) (join (single (P := covered) (i := 424) w424) (single (P := covered) (i := 425) w425)))) (join (join (single (P := covered) (i := 426) w426) (join (single (P := covered) (i := 427) w427) (single (P := covered) (i := 428) w428))) (join (single (P := covered) (i := 429) w429) (join (single (P := covered) (i := 430) w430) (single (P := covered) (i := 431) w431))))))
end PairBits.High.Registry.Fast
