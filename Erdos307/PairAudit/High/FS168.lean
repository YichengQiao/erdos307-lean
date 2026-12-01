import Erdos307.PairAudit.High.FC033
import Erdos307.PairAudit.High.FC034
import Erdos307.PairAudit.High.FC035
import Erdos307.PairAudit.High.FC036
import Erdos307.PairAudit.High.FC037
import Erdos307.PairAudit.High.FC038
import Erdos307.PairAudit.High.FC039

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w168 : covered 168 := by
  change Span _ 0 1
  exact (span_of_segment b168_0)
theorem w169 : covered 169 := by
  change Span _ 0 6
  exact (span_of_segment b169_0)
theorem w170 : covered 170 := by
  change Span _ 0 2
  exact (span_of_segment b170_0)
theorem w171 : covered 171 := by
  change Span _ 0 2
  exact (span_of_segment b171_0)
theorem w172 : covered 172 := by
  change Span _ 0 3
  exact (span_of_segment b172_0)
theorem w173 : covered 173 := by
  change Span _ 0 2
  exact (span_of_segment b173_0)
theorem w174 : covered 174 := by
  change Span _ 0 5
  exact (span_of_segment b174_0)
theorem w175 : covered 175 := by
  change Span _ 0 1
  exact (span_of_segment b175_0)
theorem w176 : covered 176 := by
  change Span _ 0 2
  exact (span_of_segment b176_0)
theorem w177 : covered 177 := by
  change Span _ 0 1
  exact (span_of_segment b177_0)
theorem w178 : covered 178 := by
  change Span _ 0 18
  exact (join (span_of_segment b178_0) (span_of_segment b178_16))
theorem w179 : covered 179 := by
  change Span _ 0 4
  exact (span_of_segment b179_0)
theorem w180 : covered 180 := by
  change Span _ 0 1
  exact (span_of_segment b180_0)
theorem w181 : covered 181 := by
  change Span _ 0 3
  exact (span_of_segment b181_0)
theorem w182 : covered 182 := by
  change Span _ 0 1
  exact (span_of_segment b182_0)
theorem w183 : covered 183 := by
  change Span _ 0 4
  exact (span_of_segment b183_0)
theorem w184 : covered 184 := by
  change Span _ 0 2
  exact (span_of_segment b184_0)
theorem w185 : covered 185 := by
  change Span _ 0 2
  exact (span_of_segment b185_0)
theorem w186 : covered 186 := by
  change Span _ 0 2
  exact (span_of_segment b186_0)
theorem w187 : covered 187 := by
  change Span _ 0 16
  exact (span_of_segment b187_0)
theorem w188 : covered 188 := by
  change Span _ 0 1
  exact (span_of_segment b188_0)
theorem w189 : covered 189 := by
  change Span _ 0 2
  exact (span_of_segment b189_0)
theorem w190 : covered 190 := by
  change Span _ 0 201
  exact (join (join (join (span_of_segment b190_0) (join (span_of_segment b190_16) (span_of_segment b190_32))) (join (span_of_segment b190_48) (join (span_of_segment b190_64) (span_of_segment b190_80)))) (join (join (span_of_segment b190_96) (join (span_of_segment b190_112) (span_of_segment b190_128))) (join (join (span_of_segment b190_144) (span_of_segment b190_160)) (join (span_of_segment b190_176) (span_of_segment b190_192)))))
theorem w191 : covered 191 := by
  change Span _ 0 1
  exact (span_of_segment b191_0)
theorem covers168 : Span covered 168 192 := (join (join (join (join (single (P := covered) (i := 168) w168) (join (single (P := covered) (i := 169) w169) (single (P := covered) (i := 170) w170))) (join (single (P := covered) (i := 171) w171) (join (single (P := covered) (i := 172) w172) (single (P := covered) (i := 173) w173)))) (join (join (single (P := covered) (i := 174) w174) (join (single (P := covered) (i := 175) w175) (single (P := covered) (i := 176) w176))) (join (single (P := covered) (i := 177) w177) (join (single (P := covered) (i := 178) w178) (single (P := covered) (i := 179) w179))))) (join (join (join (single (P := covered) (i := 180) w180) (join (single (P := covered) (i := 181) w181) (single (P := covered) (i := 182) w182))) (join (single (P := covered) (i := 183) w183) (join (single (P := covered) (i := 184) w184) (single (P := covered) (i := 185) w185)))) (join (join (single (P := covered) (i := 186) w186) (join (single (P := covered) (i := 187) w187) (single (P := covered) (i := 188) w188))) (join (single (P := covered) (i := 189) w189) (join (single (P := covered) (i := 190) w190) (single (P := covered) (i := 191) w191))))))
end PairBits.High.Registry.Fast
