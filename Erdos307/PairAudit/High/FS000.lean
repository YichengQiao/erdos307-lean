import Erdos307.PairAudit.High.FC000
import Erdos307.PairAudit.High.FC001
import Erdos307.PairAudit.High.FC002
import Erdos307.PairAudit.High.FC003

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem w000 : covered 0 := by
  change Span _ 0 2
  exact (span_of_segment b000_0)
theorem w001 : covered 1 := by
  change Span _ 0 3
  exact (span_of_segment b001_0)
theorem w002 : covered 2 := by
  change Span _ 0 7
  exact (span_of_segment b002_0)
theorem w003 : covered 3 := by
  change Span _ 0 1
  exact (span_of_segment b003_0)
theorem w004 : covered 4 := by
  change Span _ 0 1
  exact (span_of_segment b004_0)
theorem w005 : covered 5 := by
  change Span _ 0 6
  exact (span_of_segment b005_0)
theorem w006 : covered 6 := by
  change Span _ 0 1
  exact (span_of_segment b006_0)
theorem w007 : covered 7 := by
  change Span _ 0 4
  exact (span_of_segment b007_0)
theorem w008 : covered 8 := by
  change Span _ 0 7
  exact (span_of_segment b008_0)
theorem w009 : covered 9 := by
  change Span _ 0 98
  exact (join (join (span_of_segment b009_0) (join (span_of_segment b009_16) (span_of_segment b009_32))) (join (join (span_of_segment b009_48) (span_of_segment b009_64)) (join (span_of_segment b009_80) (span_of_segment b009_96))))
theorem w010 : covered 10 := by
  change Span _ 0 1
  exact (span_of_segment b010_0)
theorem w011 : covered 11 := by
  change Span _ 0 1
  exact (span_of_segment b011_0)
theorem w012 : covered 12 := by
  change Span _ 0 1
  exact (span_of_segment b012_0)
theorem w013 : covered 13 := by
  change Span _ 0 2
  exact (span_of_segment b013_0)
theorem w014 : covered 14 := by
  change Span _ 0 5
  exact (span_of_segment b014_0)
theorem w015 : covered 15 := by
  change Span _ 0 10
  exact (span_of_segment b015_0)
theorem w016 : covered 16 := by
  change Span _ 0 1
  exact (span_of_segment b016_0)
theorem w017 : covered 17 := by
  change Span _ 0 22
  exact (join (span_of_segment b017_0) (span_of_segment b017_16))
theorem w018 : covered 18 := by
  change Span _ 0 5
  exact (span_of_segment b018_0)
theorem w019 : covered 19 := by
  change Span _ 0 5
  exact (span_of_segment b019_0)
theorem w020 : covered 20 := by
  change Span _ 0 1
  exact (span_of_segment b020_0)
theorem w021 : covered 21 := by
  change Span _ 0 2
  exact (span_of_segment b021_0)
theorem w022 : covered 22 := by
  change Span _ 0 1
  exact (span_of_segment b022_0)
theorem w023 : covered 23 := by
  change Span _ 0 1
  exact (span_of_segment b023_0)
theorem covers000 : Span covered 0 24 := (join (join (join (join (single (P := covered) (i := 0) w000) (join (single (P := covered) (i := 1) w001) (single (P := covered) (i := 2) w002))) (join (single (P := covered) (i := 3) w003) (join (single (P := covered) (i := 4) w004) (single (P := covered) (i := 5) w005)))) (join (join (single (P := covered) (i := 6) w006) (join (single (P := covered) (i := 7) w007) (single (P := covered) (i := 8) w008))) (join (single (P := covered) (i := 9) w009) (join (single (P := covered) (i := 10) w010) (single (P := covered) (i := 11) w011))))) (join (join (join (single (P := covered) (i := 12) w012) (join (single (P := covered) (i := 13) w013) (single (P := covered) (i := 14) w014))) (join (single (P := covered) (i := 15) w015) (join (single (P := covered) (i := 16) w016) (single (P := covered) (i := 17) w017)))) (join (join (single (P := covered) (i := 18) w018) (join (single (P := covered) (i := 19) w019) (single (P := covered) (i := 20) w020))) (join (single (P := covered) (i := 21) w021) (join (single (P := covered) (i := 22) w022) (single (P := covered) (i := 23) w023))))))
end PairBits.High.Registry.Fast
