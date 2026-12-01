module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1817F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime192587 : Nat.Prime 192587 := by norm_num

private theorem ecPrime1156677523 : Nat.Prime 1156677523 := by
  refine fastPratt 1156677523 7 31 [2, 3, 7, 11, 13, 192587] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime13 | exact ecPrime192587

public theorem primeLeaf : Nat.Prime 1156677523 := ecPrime1156677523

end TailCertificate.DNew.P1817F0

public theorem TailCertificate.DNew.prime_1156677523 : Nat.Prime 1156677523 := TailCertificate.DNew.P1817F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1156677523


namespace TailCertificate.DNew.P1817F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime787 : Nat.Prime 787 := by norm_num

private theorem ecPrime1583 : Nat.Prime 1583 := by norm_num

private theorem ecPrime1753 : Nat.Prime 1753 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime1850293 : Nat.Prime 1850293 := by
  refine fastPratt 1850293 5 21 [2, 2, 3, 3, 103, 499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime103 | exact ecPrime499

private theorem ecPrime41076489797657 : Nat.Prime 41076489797657 := by
  refine fastPratt 41076489797657 3 46 [2, 2, 2, 1583, 1753, 1850293] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1583 | exact ecPrime1753 | exact ecPrime1850293

private theorem ecPrime64654394941512119 : Nat.Prime 64654394941512119 := by
  refine fastPratt 64654394941512119 7 56 [2, 787, 41076489797657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime787 | exact ecPrime41076489797657

public theorem primeLeaf : Nat.Prime 64654394941512119 := ecPrime64654394941512119

end TailCertificate.DNew.P1817F1

public theorem TailCertificate.DNew.prime_64654394941512119 : Nat.Prime 64654394941512119 := TailCertificate.DNew.P1817F1.primeLeaf

#print axioms TailCertificate.DNew.prime_64654394941512119


namespace TailCertificate.DNew.P1817F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1693 : Nat.Prime 1693 := by norm_num

private theorem ecPrime4841981 : Nat.Prime 4841981 := by
  refine fastPratt 4841981 2 23 [2, 2, 5, 11, 13, 1693] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime13 | exact ecPrime1693

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime18683183 : Nat.Prime 18683183 := by
  refine fastPratt 18683183 5 25 [2, 7, 73, 101, 181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime73 | exact ecPrime101 | exact ecPrime181

private theorem ecPrime542781702633139 : Nat.Prime 542781702633139 := by
  refine fastPratt 542781702633139 2 49 [2, 3, 4841981, 18683183] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4841981 | exact ecPrime18683183

private theorem ecPrime21033876540439402529 : Nat.Prime 21033876540439402529 := by
  refine fastPratt 21033876540439402529 3 65 [2, 2, 2, 2, 2, 7, 173, 542781702633139] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime173 | exact ecPrime542781702633139

public theorem primeLeaf : Nat.Prime 21033876540439402529 := ecPrime21033876540439402529

end TailCertificate.DNew.P1817F2

public theorem TailCertificate.DNew.prime_21033876540439402529 : Nat.Prime 21033876540439402529 := TailCertificate.DNew.P1817F2.primeLeaf

#print axioms TailCertificate.DNew.prime_21033876540439402529


namespace TailCertificate.DNew.P1817F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime214559 : Nat.Prime 214559 := by norm_num

private theorem ecPrime895721 : Nat.Prime 895721 := by norm_num

private theorem ecPrime899711 : Nat.Prime 899711 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime240151 : Nat.Prime 240151 := by norm_num

private theorem ecPrime222182902181 : Nat.Prime 222182902181 := by
  refine fastPratt 222182902181 2 38 [2, 2, 5, 167, 277, 240151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime167 | exact ecPrime277 | exact ecPrime240151

private theorem ecPrime10478864143541110794005405864829209993 : Nat.Prime 10478864143541110794005405864829209993 := by
  refine blsCheck 10478864143541110794005405864829209993 9810452696502315258626168554913822727 1686812593358152 679130220378281 3682820 679130220378280 51 [2, 2, 2, 13, 73, 222182902181] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime73 | exact ecPrime222182902181

private theorem ecPrime20957728287082221588010811729658419987 : Nat.Prime 20957728287082221588010811729658419987 := by
  refine fastPratt 20957728287082221588010811729658419987 2 124 [2, 10478864143541110794005405864829209993] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime10478864143541110794005405864829209993

private theorem ecPrime13203368820861799600446811389684804591811 : Nat.Prime 13203368820861799600446811389684804591811 := by
  refine fastPratt 13203368820861799600446811389684804591811 2 134 [2, 3, 3, 5, 7, 20957728287082221588010811729658419987] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime20957728287082221588010811729658419987

private theorem ecPrime4566014365856136468986777129884687323420766747005260080439 : Nat.Prime 4566014365856136468986777129884687323420766747005260080439 := by
  refine fastPratt 4566014365856136468986777129884687323420766747005260080439 19 192 [2, 214559, 895721, 899711, 13203368820861799600446811389684804591811] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime214559 | exact ecPrime895721 | exact ecPrime899711 | exact ecPrime13203368820861799600446811389684804591811

private theorem ecPrime51679328624466143439201342144534401375805680600426260947509355263 : Nat.Prime 51679328624466143439201342144534401375805680600426260947509355263 := by
  refine fastPratt 51679328624466143439201342144534401375805680600426260947509355263 5 215 [2, 7, 47, 103, 167, 4566014365856136468986777129884687323420766747005260080439] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime47 | exact ecPrime103 | exact ecPrime167 | exact ecPrime4566014365856136468986777129884687323420766747005260080439

public theorem primeLeaf : Nat.Prime 51679328624466143439201342144534401375805680600426260947509355263 := ecPrime51679328624466143439201342144534401375805680600426260947509355263

end TailCertificate.DNew.P1817F3

public theorem TailCertificate.DNew.prime_51679328624466143439201342144534401375805680600426260947509355263 : Nat.Prime 51679328624466143439201342144534401375805680600426260947509355263 := TailCertificate.DNew.P1817F3.primeLeaf

#print axioms TailCertificate.DNew.prime_51679328624466143439201342144534401375805680600426260947509355263

