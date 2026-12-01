import Erdos307.PairAudit.High.FC053
import Erdos307.PairAudit.High.FC054
import Erdos307.PairAudit.High.FC055
import Erdos307.PairAudit.High.FC056
import Erdos307.PairAudit.High.FC057
import Erdos307.PairAudit.High.FC058
import Erdos307.PairAudit.High.FC059

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w288 : covered 288 := by
  change Span _ 0 1
  exact (span_of_segment b288_0)
theorem w289 : covered 289 := by
  change Span _ 0 1
  exact (span_of_segment b289_0)
theorem w290 : covered 290 := by
  change Span _ 0 6
  exact (span_of_segment b290_0)
theorem w291 : covered 291 := by
  change Span _ 0 2
  exact (span_of_segment b291_0)
theorem w292 : covered 292 := by
  change Span _ 0 1
  exact (span_of_segment b292_0)
theorem w293 : covered 293 := by
  change Span _ 0 3
  exact (span_of_segment b293_0)
theorem w294 : covered 294 := by
  change Span _ 0 126
  exact (join (join (join (span_of_segment b294_0) (span_of_segment b294_16)) (join (span_of_segment b294_32) (span_of_segment b294_48))) (join (join (span_of_segment b294_64) (span_of_segment b294_80)) (join (span_of_segment b294_96) (span_of_segment b294_112))))
theorem w295 : covered 295 := by
  change Span _ 0 5
  exact (span_of_segment b295_0)
theorem w296 : covered 296 := by
  change Span _ 0 1
  exact (span_of_segment b296_0)
theorem w297 : covered 297 := by
  change Span _ 0 44
  exact (join (span_of_segment b297_0) (join (span_of_segment b297_16) (span_of_segment b297_32)))
theorem w298 : covered 298 := by
  change Span _ 0 2
  exact (span_of_segment b298_0)
theorem w299 : covered 299 := by
  change Span _ 0 8
  exact (span_of_segment b299_0)
theorem w300 : covered 300 := by
  change Span _ 0 3
  exact (span_of_segment b300_0)
theorem w301 : covered 301 := by
  change Span _ 0 1
  exact (span_of_segment b301_0)
theorem w302 : covered 302 := by
  change Span _ 0 9
  exact (span_of_segment b302_0)
theorem w303 : covered 303 := by
  change Span _ 0 15
  exact (span_of_segment b303_0)
theorem w304 : covered 304 := by
  change Span _ 0 3
  exact (span_of_segment b304_0)
theorem w305 : covered 305 := by
  change Span _ 0 2
  exact (span_of_segment b305_0)
theorem w306 : covered 306 := by
  change Span _ 0 2
  exact (span_of_segment b306_0)
theorem w307 : covered 307 := by
  change Span _ 0 12
  exact (span_of_segment b307_0)
theorem w308 : covered 308 := by
  change Span _ 0 1
  exact (span_of_segment b308_0)
theorem w309 : covered 309 := by
  change Span _ 0 1
  exact (span_of_segment b309_0)
theorem w310 : covered 310 := by
  change Span _ 0 3
  exact (span_of_segment b310_0)
theorem w311 : covered 311 := by
  change Span _ 0 4
  exact (span_of_segment b311_0)
theorem covers288 : Span covered 288 312 := (join (join (join (join (single (P := covered) (i := 288) w288) (join (single (P := covered) (i := 289) w289) (single (P := covered) (i := 290) w290))) (join (single (P := covered) (i := 291) w291) (join (single (P := covered) (i := 292) w292) (single (P := covered) (i := 293) w293)))) (join (join (single (P := covered) (i := 294) w294) (join (single (P := covered) (i := 295) w295) (single (P := covered) (i := 296) w296))) (join (single (P := covered) (i := 297) w297) (join (single (P := covered) (i := 298) w298) (single (P := covered) (i := 299) w299))))) (join (join (join (single (P := covered) (i := 300) w300) (join (single (P := covered) (i := 301) w301) (single (P := covered) (i := 302) w302))) (join (single (P := covered) (i := 303) w303) (join (single (P := covered) (i := 304) w304) (single (P := covered) (i := 305) w305)))) (join (join (single (P := covered) (i := 306) w306) (join (single (P := covered) (i := 307) w307) (single (P := covered) (i := 308) w308))) (join (single (P := covered) (i := 309) w309) (join (single (P := covered) (i := 310) w310) (single (P := covered) (i := 311) w311))))))
end PairBits.High.Registry.Fast
