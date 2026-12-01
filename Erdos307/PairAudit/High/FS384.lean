import Erdos307.PairAudit.High.FC075
import Erdos307.PairAudit.High.FC076
import Erdos307.PairAudit.High.FC077
import Erdos307.PairAudit.High.FC078
import Erdos307.PairAudit.High.FC079
import Erdos307.PairAudit.High.FC080
import Erdos307.PairAudit.High.FC081
import Erdos307.PairAudit.High.FC082
import Erdos307.PairAudit.High.FC083

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w384 : covered 384 := by
  change Span _ 0 2
  exact (span_of_segment b384_0)
theorem w385 : covered 385 := by
  change Span _ 0 1
  exact (span_of_segment b385_0)
theorem w386 : covered 386 := by
  change Span _ 0 3
  exact (span_of_segment b386_0)
theorem w387 : covered 387 := by
  change Span _ 0 3
  exact (span_of_segment b387_0)
theorem w388 : covered 388 := by
  change Span _ 0 3
  exact (span_of_segment b388_0)
theorem w389 : covered 389 := by
  change Span _ 0 1
  exact (span_of_segment b389_0)
theorem w390 : covered 390 := by
  change Span _ 0 3
  exact (span_of_segment b390_0)
theorem w391 : covered 391 := by
  change Span _ 0 4
  exact (span_of_segment b391_0)
theorem w392 : covered 392 := by
  change Span _ 0 15
  exact (span_of_segment b392_0)
theorem w393 : covered 393 := by
  change Span _ 0 8
  exact (span_of_segment b393_0)
theorem w394 : covered 394 := by
  change Span _ 0 4
  exact (span_of_segment b394_0)
theorem w395 : covered 395 := by
  change Span _ 0 4
  exact (span_of_segment b395_0)
theorem w396 : covered 396 := by
  change Span _ 0 3
  exact (span_of_segment b396_0)
theorem w397 : covered 397 := by
  change Span _ 0 1
  exact (span_of_segment b397_0)
theorem w398 : covered 398 := by
  change Span _ 0 23
  exact (join (span_of_segment b398_0) (span_of_segment b398_16))
theorem w399 : covered 399 := by
  change Span _ 0 260
  exact (join (join (join (join (span_of_segment b399_0) (span_of_segment b399_16)) (join (span_of_segment b399_32) (span_of_segment b399_48))) (join (join (span_of_segment b399_64) (span_of_segment b399_80)) (join (span_of_segment b399_96) (span_of_segment b399_112)))) (join (join (join (span_of_segment b399_128) (span_of_segment b399_144)) (join (span_of_segment b399_160) (span_of_segment b399_176))) (join (join (span_of_segment b399_192) (span_of_segment b399_208)) (join (span_of_segment b399_224) (join (span_of_segment b399_240) (span_of_segment b399_256))))))
theorem w400 : covered 400 := by
  change Span _ 0 1
  exact (span_of_segment b400_0)
theorem w401 : covered 401 := by
  change Span _ 0 3
  exact (span_of_segment b401_0)
theorem w402 : covered 402 := by
  change Span _ 0 5
  exact (span_of_segment b402_0)
theorem w403 : covered 403 := by
  change Span _ 0 3
  exact (span_of_segment b403_0)
theorem w404 : covered 404 := by
  change Span _ 0 4
  exact (span_of_segment b404_0)
theorem w405 : covered 405 := by
  change Span _ 0 1
  exact (span_of_segment b405_0)
theorem w406 : covered 406 := by
  change Span _ 0 1
  exact (span_of_segment b406_0)
theorem w407 : covered 407 := by
  change Span _ 0 1
  exact (span_of_segment b407_0)
theorem covers384 : Span covered 384 408 := (join (join (join (join (single (P := covered) (i := 384) w384) (join (single (P := covered) (i := 385) w385) (single (P := covered) (i := 386) w386))) (join (single (P := covered) (i := 387) w387) (join (single (P := covered) (i := 388) w388) (single (P := covered) (i := 389) w389)))) (join (join (single (P := covered) (i := 390) w390) (join (single (P := covered) (i := 391) w391) (single (P := covered) (i := 392) w392))) (join (single (P := covered) (i := 393) w393) (join (single (P := covered) (i := 394) w394) (single (P := covered) (i := 395) w395))))) (join (join (join (single (P := covered) (i := 396) w396) (join (single (P := covered) (i := 397) w397) (single (P := covered) (i := 398) w398))) (join (single (P := covered) (i := 399) w399) (join (single (P := covered) (i := 400) w400) (single (P := covered) (i := 401) w401)))) (join (join (single (P := covered) (i := 402) w402) (join (single (P := covered) (i := 403) w403) (single (P := covered) (i := 404) w404))) (join (single (P := covered) (i := 405) w405) (join (single (P := covered) (i := 406) w406) (single (P := covered) (i := 407) w407))))))
end PairBits.High.Registry.Fast
