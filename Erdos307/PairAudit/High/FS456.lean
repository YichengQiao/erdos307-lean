import Erdos307.PairAudit.High.FC087
import Erdos307.PairAudit.High.FC088
import Erdos307.PairAudit.High.FC089
import Erdos307.PairAudit.High.FC090
import Erdos307.PairAudit.High.FC091
import Erdos307.PairAudit.High.FC092
import Erdos307.PairAudit.High.FC093
import Erdos307.PairAudit.High.FC094
import Erdos307.PairAudit.High.FC095
import Erdos307.PairAudit.High.FC096
import Erdos307.PairAudit.High.FC097
import Erdos307.PairAudit.High.FC098
import Erdos307.PairAudit.High.FC099
import Erdos307.PairAudit.High.FC100
import Erdos307.PairAudit.High.FC101
import Erdos307.PairAudit.High.FC102

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w456 : covered 456 := by
  change Span _ 0 1
  exact (span_of_segment b456_0)
theorem w457 : covered 457 := by
  change Span _ 0 1
  exact (span_of_segment b457_0)
theorem w458 : covered 458 := by
  change Span _ 0 18
  exact (join (span_of_segment b458_0) (span_of_segment b458_16))
theorem w459 : covered 459 := by
  change Span _ 0 6
  exact (span_of_segment b459_0)
theorem w460 : covered 460 := by
  change Span _ 0 3
  exact (span_of_segment b460_0)
theorem w461 : covered 461 := by
  change Span _ 0 1
  exact (span_of_segment b461_0)
theorem w462 : covered 462 := by
  change Span _ 0 1
  exact (span_of_segment b462_0)
theorem w463 : covered 463 := by
  change Span _ 0 36
  exact (join (span_of_segment b463_0) (join (span_of_segment b463_16) (span_of_segment b463_32)))
theorem w464 : covered 464 := by
  change Span _ 0 1
  exact (span_of_segment b464_0)
theorem w465 : covered 465 := by
  change Span _ 0 1
  exact (span_of_segment b465_0)
theorem w466 : covered 466 := by
  change Span _ 0 299
  exact (join (join (join (join (span_of_segment b466_0) (span_of_segment b466_16)) (join (span_of_segment b466_32) (span_of_segment b466_48))) (join (join (span_of_segment b466_64) (span_of_segment b466_80)) (join (span_of_segment b466_96) (join (span_of_segment b466_112) (span_of_segment b466_128))))) (join (join (join (span_of_segment b466_144) (span_of_segment b466_160)) (join (span_of_segment b466_176) (join (span_of_segment b466_192) (span_of_segment b466_208)))) (join (join (span_of_segment b466_224) (span_of_segment b466_240)) (join (span_of_segment b466_256) (join (span_of_segment b466_272) (span_of_segment b466_288))))))
theorem w467 : covered 467 := by
  change Span _ 0 132
  exact (join (join (join (span_of_segment b467_0) (span_of_segment b467_16)) (join (span_of_segment b467_32) (span_of_segment b467_48))) (join (join (span_of_segment b467_64) (span_of_segment b467_80)) (join (span_of_segment b467_96) (join (span_of_segment b467_112) (span_of_segment b467_128)))))
theorem w468 : covered 468 := by
  change Span _ 0 42
  exact (join (span_of_segment b468_0) (join (span_of_segment b468_16) (span_of_segment b468_32)))
theorem w469 : covered 469 := by
  change Span _ 0 1
  exact (span_of_segment b469_0)
theorem w470 : covered 470 := by
  change Span _ 0 5
  exact (span_of_segment b470_0)
theorem w471 : covered 471 := by
  change Span _ 0 3
  exact (span_of_segment b471_0)
theorem w472 : covered 472 := by
  change Span _ 0 1
  exact (span_of_segment b472_0)
theorem w473 : covered 473 := by
  change Span _ 0 1
  exact (span_of_segment b473_0)
theorem w474 : covered 474 := by
  change Span _ 0 93
  exact (join (join (span_of_segment b474_0) (join (span_of_segment b474_16) (span_of_segment b474_32))) (join (span_of_segment b474_48) (join (span_of_segment b474_64) (span_of_segment b474_80))))
theorem w475 : covered 475 := by
  change Span _ 0 21
  exact (join (span_of_segment b475_0) (span_of_segment b475_16))
theorem w476 : covered 476 := by
  change Span _ 0 24
  exact (join (span_of_segment b476_0) (span_of_segment b476_16))
theorem w477 : covered 477 := by
  change Span _ 0 3
  exact (span_of_segment b477_0)
theorem w478 : covered 478 := by
  change Span _ 0 1
  exact (span_of_segment b478_0)
theorem w479 : covered 479 := by
  change Span _ 0 9
  exact (span_of_segment b479_0)
theorem covers456 : Span covered 456 480 := (join (join (join (join (single (P := covered) (i := 456) w456) (join (single (P := covered) (i := 457) w457) (single (P := covered) (i := 458) w458))) (join (single (P := covered) (i := 459) w459) (join (single (P := covered) (i := 460) w460) (single (P := covered) (i := 461) w461)))) (join (join (single (P := covered) (i := 462) w462) (join (single (P := covered) (i := 463) w463) (single (P := covered) (i := 464) w464))) (join (single (P := covered) (i := 465) w465) (join (single (P := covered) (i := 466) w466) (single (P := covered) (i := 467) w467))))) (join (join (join (single (P := covered) (i := 468) w468) (join (single (P := covered) (i := 469) w469) (single (P := covered) (i := 470) w470))) (join (single (P := covered) (i := 471) w471) (join (single (P := covered) (i := 472) w472) (single (P := covered) (i := 473) w473)))) (join (join (single (P := covered) (i := 474) w474) (join (single (P := covered) (i := 475) w475) (single (P := covered) (i := 476) w476))) (join (single (P := covered) (i := 477) w477) (join (single (P := covered) (i := 478) w478) (single (P := covered) (i := 479) w479))))))
end PairBits.High.Registry.Fast
