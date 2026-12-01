import Erdos307.PairAudit.High.FC032
import Erdos307.PairAudit.High.FC033

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w144 : covered 144 := by
  change Span _ 0 2
  exact (span_of_segment b144_0)
theorem w145 : covered 145 := by
  change Span _ 0 1
  exact (span_of_segment b145_0)
theorem w146 : covered 146 := by
  change Span _ 0 2
  exact (span_of_segment b146_0)
theorem w147 : covered 147 := by
  change Span _ 0 1
  exact (span_of_segment b147_0)
theorem w148 : covered 148 := by
  change Span _ 0 1
  exact (span_of_segment b148_0)
theorem w149 : covered 149 := by
  change Span _ 0 2
  exact (span_of_segment b149_0)
theorem w150 : covered 150 := by
  change Span _ 0 3
  exact (span_of_segment b150_0)
theorem w151 : covered 151 := by
  change Span _ 0 2
  exact (span_of_segment b151_0)
theorem w152 : covered 152 := by
  change Span _ 0 2
  exact (span_of_segment b152_0)
theorem w153 : covered 153 := by
  change Span _ 0 4
  exact (span_of_segment b153_0)
theorem w154 : covered 154 := by
  change Span _ 0 2
  exact (span_of_segment b154_0)
theorem w155 : covered 155 := by
  change Span _ 0 1
  exact (span_of_segment b155_0)
theorem w156 : covered 156 := by
  change Span _ 0 2
  exact (span_of_segment b156_0)
theorem w157 : covered 157 := by
  change Span _ 0 1
  exact (span_of_segment b157_0)
theorem w158 : covered 158 := by
  change Span _ 0 1
  exact (span_of_segment b158_0)
theorem w159 : covered 159 := by
  change Span _ 0 10
  exact (span_of_segment b159_0)
theorem w160 : covered 160 := by
  change Span _ 0 8
  exact (span_of_segment b160_0)
theorem w161 : covered 161 := by
  change Span _ 0 2
  exact (span_of_segment b161_0)
theorem w162 : covered 162 := by
  change Span _ 0 4
  exact (span_of_segment b162_0)
theorem w163 : covered 163 := by
  change Span _ 0 1
  exact (span_of_segment b163_0)
theorem w164 : covered 164 := by
  change Span _ 0 1
  exact (span_of_segment b164_0)
theorem w165 : covered 165 := by
  change Span _ 0 2
  exact (span_of_segment b165_0)
theorem w166 : covered 166 := by
  change Span _ 0 2
  exact (span_of_segment b166_0)
theorem w167 : covered 167 := by
  change Span _ 0 1
  exact (span_of_segment b167_0)
theorem covers144 : Span covered 144 168 := (join (join (join (join (single (P := covered) (i := 144) w144) (join (single (P := covered) (i := 145) w145) (single (P := covered) (i := 146) w146))) (join (single (P := covered) (i := 147) w147) (join (single (P := covered) (i := 148) w148) (single (P := covered) (i := 149) w149)))) (join (join (single (P := covered) (i := 150) w150) (join (single (P := covered) (i := 151) w151) (single (P := covered) (i := 152) w152))) (join (single (P := covered) (i := 153) w153) (join (single (P := covered) (i := 154) w154) (single (P := covered) (i := 155) w155))))) (join (join (join (single (P := covered) (i := 156) w156) (join (single (P := covered) (i := 157) w157) (single (P := covered) (i := 158) w158))) (join (single (P := covered) (i := 159) w159) (join (single (P := covered) (i := 160) w160) (single (P := covered) (i := 161) w161)))) (join (join (single (P := covered) (i := 162) w162) (join (single (P := covered) (i := 163) w163) (single (P := covered) (i := 164) w164))) (join (single (P := covered) (i := 165) w165) (join (single (P := covered) (i := 166) w166) (single (P := covered) (i := 167) w167))))))
end PairBits.High.Registry.Fast
