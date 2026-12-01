import Erdos307.PairAudit.High.FC026
import Erdos307.PairAudit.High.FC027
import Erdos307.PairAudit.High.FC028
import Erdos307.PairAudit.High.FC029
import Erdos307.PairAudit.High.FC030
import Erdos307.PairAudit.High.FC031
import Erdos307.PairAudit.High.FC032

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w120 : covered 120 := by
  change Span _ 0 124
  exact (join (join (join (span_of_segment b120_0) (span_of_segment b120_16)) (join (span_of_segment b120_32) (span_of_segment b120_48))) (join (join (span_of_segment b120_64) (span_of_segment b120_80)) (join (span_of_segment b120_96) (span_of_segment b120_112))))
theorem w121 : covered 121 := by
  change Span _ 0 56
  exact (join (join (span_of_segment b121_0) (span_of_segment b121_16)) (join (span_of_segment b121_32) (span_of_segment b121_48)))
theorem w122 : covered 122 := by
  change Span _ 0 2
  exact (span_of_segment b122_0)
theorem w123 : covered 123 := by
  change Span _ 0 4
  exact (span_of_segment b123_0)
theorem w124 : covered 124 := by
  change Span _ 0 1
  exact (span_of_segment b124_0)
theorem w125 : covered 125 := by
  change Span _ 0 2
  exact (span_of_segment b125_0)
theorem w126 : covered 126 := by
  change Span _ 0 3
  exact (span_of_segment b126_0)
theorem w127 : covered 127 := by
  change Span _ 0 1
  exact (span_of_segment b127_0)
theorem w128 : covered 128 := by
  change Span _ 0 12
  exact (span_of_segment b128_0)
theorem w129 : covered 129 := by
  change Span _ 0 2
  exact (span_of_segment b129_0)
theorem w130 : covered 130 := by
  change Span _ 0 5
  exact (span_of_segment b130_0)
theorem w131 : covered 131 := by
  change Span _ 0 11
  exact (span_of_segment b131_0)
theorem w132 : covered 132 := by
  change Span _ 0 7
  exact (span_of_segment b132_0)
theorem w133 : covered 133 := by
  change Span _ 0 1
  exact (span_of_segment b133_0)
theorem w134 : covered 134 := by
  change Span _ 0 3
  exact (span_of_segment b134_0)
theorem w135 : covered 135 := by
  change Span _ 0 6
  exact (span_of_segment b135_0)
theorem w136 : covered 136 := by
  change Span _ 0 2
  exact (span_of_segment b136_0)
theorem w137 : covered 137 := by
  change Span _ 0 1
  exact (span_of_segment b137_0)
theorem w138 : covered 138 := by
  change Span _ 0 2
  exact (span_of_segment b138_0)
theorem w139 : covered 139 := by
  change Span _ 0 1
  exact (span_of_segment b139_0)
theorem w140 : covered 140 := by
  change Span _ 0 1
  exact (span_of_segment b140_0)
theorem w141 : covered 141 := by
  change Span _ 0 4
  exact (span_of_segment b141_0)
theorem w142 : covered 142 := by
  change Span _ 0 4
  exact (span_of_segment b142_0)
theorem w143 : covered 143 := by
  change Span _ 0 2
  exact (span_of_segment b143_0)
theorem covers120 : Span covered 120 144 := (join (join (join (join (single (P := covered) (i := 120) w120) (join (single (P := covered) (i := 121) w121) (single (P := covered) (i := 122) w122))) (join (single (P := covered) (i := 123) w123) (join (single (P := covered) (i := 124) w124) (single (P := covered) (i := 125) w125)))) (join (join (single (P := covered) (i := 126) w126) (join (single (P := covered) (i := 127) w127) (single (P := covered) (i := 128) w128))) (join (single (P := covered) (i := 129) w129) (join (single (P := covered) (i := 130) w130) (single (P := covered) (i := 131) w131))))) (join (join (join (single (P := covered) (i := 132) w132) (join (single (P := covered) (i := 133) w133) (single (P := covered) (i := 134) w134))) (join (single (P := covered) (i := 135) w135) (join (single (P := covered) (i := 136) w136) (single (P := covered) (i := 137) w137)))) (join (join (single (P := covered) (i := 138) w138) (join (single (P := covered) (i := 139) w139) (single (P := covered) (i := 140) w140))) (join (single (P := covered) (i := 141) w141) (join (single (P := covered) (i := 142) w142) (single (P := covered) (i := 143) w143))))))
end PairBits.High.Registry.Fast
