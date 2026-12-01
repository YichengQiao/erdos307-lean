import Erdos307.PairAudit.High.FC004
import Erdos307.PairAudit.High.FC005
import Erdos307.PairAudit.High.FC006
import Erdos307.PairAudit.High.FC007
import Erdos307.PairAudit.High.FC008
import Erdos307.PairAudit.High.FC009
import Erdos307.PairAudit.High.FC010
import Erdos307.PairAudit.High.FC011
import Erdos307.PairAudit.High.FC012
import Erdos307.PairAudit.High.FC013
import Erdos307.PairAudit.High.FC014
import Erdos307.PairAudit.High.FC015

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w024 : covered 24 := by
  change Span _ 0 7
  exact (span_of_segment b024_0)
theorem w025 : covered 25 := by
  change Span _ 0 7
  exact (span_of_segment b025_0)
theorem w026 : covered 26 := by
  change Span _ 0 3
  exact (span_of_segment b026_0)
theorem w027 : covered 27 := by
  change Span _ 0 1
  exact (span_of_segment b027_0)
theorem w028 : covered 28 := by
  change Span _ 0 2
  exact (span_of_segment b028_0)
theorem w029 : covered 29 := by
  change Span _ 0 1
  exact (span_of_segment b029_0)
theorem w030 : covered 30 := by
  change Span _ 0 2
  exact (span_of_segment b030_0)
theorem w031 : covered 31 := by
  change Span _ 0 86
  exact (join (join (span_of_segment b031_0) (join (span_of_segment b031_16) (span_of_segment b031_32))) (join (span_of_segment b031_48) (join (span_of_segment b031_64) (span_of_segment b031_80))))
theorem w032 : covered 32 := by
  change Span _ 0 2
  exact (span_of_segment b032_0)
theorem w033 : covered 33 := by
  change Span _ 0 32
  exact (join (span_of_segment b033_0) (span_of_segment b033_16))
theorem w034 : covered 34 := by
  change Span _ 0 2
  exact (span_of_segment b034_0)
theorem w035 : covered 35 := by
  change Span _ 0 1
  exact (span_of_segment b035_0)
theorem w036 : covered 36 := by
  change Span _ 0 1
  exact (span_of_segment b036_0)
theorem w037 : covered 37 := by
  change Span _ 0 3
  exact (span_of_segment b037_0)
theorem w038 : covered 38 := by
  change Span _ 0 1
  exact (span_of_segment b038_0)
theorem w039 : covered 39 := by
  change Span _ 0 1
  exact (span_of_segment b039_0)
theorem w040 : covered 40 := by
  change Span _ 0 5
  exact (span_of_segment b040_0)
theorem w041 : covered 41 := by
  change Span _ 0 1
  exact (span_of_segment b041_0)
theorem w042 : covered 42 := by
  change Span _ 0 3
  exact (span_of_segment b042_0)
theorem w043 : covered 43 := by
  change Span _ 0 336
  exact (join (join (join (join (span_of_segment b043_0) (span_of_segment b043_16)) (join (span_of_segment b043_32) (join (span_of_segment b043_48) (span_of_segment b043_64)))) (join (join (span_of_segment b043_80) (span_of_segment b043_96)) (join (span_of_segment b043_112) (join (span_of_segment b043_128) (span_of_segment b043_144))))) (join (join (join (span_of_segment b043_160) (span_of_segment b043_176)) (join (span_of_segment b043_192) (join (span_of_segment b043_208) (span_of_segment b043_224)))) (join (join (span_of_segment b043_240) (join (span_of_segment b043_256) (span_of_segment b043_272))) (join (span_of_segment b043_288) (join (span_of_segment b043_304) (span_of_segment b043_320))))))
theorem w044 : covered 44 := by
  change Span _ 0 7
  exact (span_of_segment b044_0)
theorem w045 : covered 45 := by
  change Span _ 0 1
  exact (span_of_segment b045_0)
theorem w046 : covered 46 := by
  change Span _ 0 3
  exact (span_of_segment b046_0)
theorem w047 : covered 47 := by
  change Span _ 0 3
  exact (span_of_segment b047_0)
theorem covers024 : Span covered 24 48 := (join (join (join (join (single (P := covered) (i := 24) w024) (join (single (P := covered) (i := 25) w025) (single (P := covered) (i := 26) w026))) (join (single (P := covered) (i := 27) w027) (join (single (P := covered) (i := 28) w028) (single (P := covered) (i := 29) w029)))) (join (join (single (P := covered) (i := 30) w030) (join (single (P := covered) (i := 31) w031) (single (P := covered) (i := 32) w032))) (join (single (P := covered) (i := 33) w033) (join (single (P := covered) (i := 34) w034) (single (P := covered) (i := 35) w035))))) (join (join (join (single (P := covered) (i := 36) w036) (join (single (P := covered) (i := 37) w037) (single (P := covered) (i := 38) w038))) (join (single (P := covered) (i := 39) w039) (join (single (P := covered) (i := 40) w040) (single (P := covered) (i := 41) w041)))) (join (join (single (P := covered) (i := 42) w042) (join (single (P := covered) (i := 43) w043) (single (P := covered) (i := 44) w044))) (join (single (P := covered) (i := 45) w045) (join (single (P := covered) (i := 46) w046) (single (P := covered) (i := 47) w047))))))
end PairBits.High.Registry.Fast
