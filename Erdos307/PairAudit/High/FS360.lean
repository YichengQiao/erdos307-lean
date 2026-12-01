import Erdos307.PairAudit.High.FC066
import Erdos307.PairAudit.High.FC067
import Erdos307.PairAudit.High.FC068
import Erdos307.PairAudit.High.FC069
import Erdos307.PairAudit.High.FC070
import Erdos307.PairAudit.High.FC071
import Erdos307.PairAudit.High.FC072
import Erdos307.PairAudit.High.FC073
import Erdos307.PairAudit.High.FC074
import Erdos307.PairAudit.High.FC075

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w360 : covered 360 := by
  change Span _ 0 3
  exact (span_of_segment b360_0)
theorem w361 : covered 361 := by
  change Span _ 0 3
  exact (span_of_segment b361_0)
theorem w362 : covered 362 := by
  change Span _ 0 2
  exact (span_of_segment b362_0)
theorem w363 : covered 363 := by
  change Span _ 0 1
  exact (span_of_segment b363_0)
theorem w364 : covered 364 := by
  change Span _ 0 1
  exact (span_of_segment b364_0)
theorem w365 : covered 365 := by
  change Span _ 0 2
  exact (span_of_segment b365_0)
theorem w366 : covered 366 := by
  change Span _ 0 2
  exact (span_of_segment b366_0)
theorem w367 : covered 367 := by
  change Span _ 0 7
  exact (span_of_segment b367_0)
theorem w368 : covered 368 := by
  change Span _ 0 10
  exact (span_of_segment b368_0)
theorem w369 : covered 369 := by
  change Span _ 0 1
  exact (span_of_segment b369_0)
theorem w370 : covered 370 := by
  change Span _ 0 5
  exact (span_of_segment b370_0)
theorem w371 : covered 371 := by
  change Span _ 0 125
  exact (join (join (join (span_of_segment b371_0) (span_of_segment b371_16)) (join (span_of_segment b371_32) (span_of_segment b371_48))) (join (join (span_of_segment b371_64) (span_of_segment b371_80)) (join (span_of_segment b371_96) (span_of_segment b371_112))))
theorem w372 : covered 372 := by
  change Span _ 0 2
  exact (span_of_segment b372_0)
theorem w373 : covered 373 := by
  change Span _ 0 1
  exact (span_of_segment b373_0)
theorem w374 : covered 374 := by
  change Span _ 0 5
  exact (span_of_segment b374_0)
theorem w375 : covered 375 := by
  change Span _ 0 5
  exact (span_of_segment b375_0)
theorem w376 : covered 376 := by
  change Span _ 0 2
  exact (span_of_segment b376_0)
theorem w377 : covered 377 := by
  change Span _ 0 20
  exact (join (span_of_segment b377_0) (span_of_segment b377_16))
theorem w378 : covered 378 := by
  change Span _ 0 2
  exact (span_of_segment b378_0)
theorem w379 : covered 379 := by
  change Span _ 0 4
  exact (span_of_segment b379_0)
theorem w380 : covered 380 := by
  change Span _ 0 8
  exact (span_of_segment b380_0)
theorem w381 : covered 381 := by
  change Span _ 0 193
  exact (join (join (join (span_of_segment b381_0) (join (span_of_segment b381_16) (span_of_segment b381_32))) (join (span_of_segment b381_48) (join (span_of_segment b381_64) (span_of_segment b381_80)))) (join (join (span_of_segment b381_96) (join (span_of_segment b381_112) (span_of_segment b381_128))) (join (join (span_of_segment b381_144) (span_of_segment b381_160)) (join (span_of_segment b381_176) (span_of_segment b381_192)))))
theorem w382 : covered 382 := by
  change Span _ 0 1
  exact (span_of_segment b382_0)
theorem w383 : covered 383 := by
  change Span _ 0 2
  exact (span_of_segment b383_0)
theorem covers360 : Span covered 360 384 := (join (join (join (join (single (P := covered) (i := 360) w360) (join (single (P := covered) (i := 361) w361) (single (P := covered) (i := 362) w362))) (join (single (P := covered) (i := 363) w363) (join (single (P := covered) (i := 364) w364) (single (P := covered) (i := 365) w365)))) (join (join (single (P := covered) (i := 366) w366) (join (single (P := covered) (i := 367) w367) (single (P := covered) (i := 368) w368))) (join (single (P := covered) (i := 369) w369) (join (single (P := covered) (i := 370) w370) (single (P := covered) (i := 371) w371))))) (join (join (join (single (P := covered) (i := 372) w372) (join (single (P := covered) (i := 373) w373) (single (P := covered) (i := 374) w374))) (join (single (P := covered) (i := 375) w375) (join (single (P := covered) (i := 376) w376) (single (P := covered) (i := 377) w377)))) (join (join (single (P := covered) (i := 378) w378) (join (single (P := covered) (i := 379) w379) (single (P := covered) (i := 380) w380))) (join (single (P := covered) (i := 381) w381) (join (single (P := covered) (i := 382) w382) (single (P := covered) (i := 383) w383))))))
end PairBits.High.Registry.Fast
