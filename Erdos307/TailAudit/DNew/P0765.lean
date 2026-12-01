module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0765F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime373 : Nat.Prime 373 := by norm_num

private theorem ecPrime7995629 : Nat.Prime 7995629 := by
  refine fastPratt 7995629 2 23 [2, 2, 23, 233, 373] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime233 | exact ecPrime373

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime5869 : Nat.Prime 5869 := by norm_num

private theorem ecPrime5880739 : Nat.Prime 5880739 := by
  refine fastPratt 5880739 2 23 [2, 3, 167, 5869] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime167 | exact ecPrime5869

private theorem ecPrime1479358702841 : Nat.Prime 1479358702841 := by
  refine fastPratt 1479358702841 3 41 [2, 2, 2, 5, 19, 331, 5880739] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime331 | exact ecPrime5880739

private theorem ecPrime304747892785247 : Nat.Prime 304747892785247 := by
  refine fastPratt 304747892785247 5 49 [2, 103, 1479358702841] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime103 | exact ecPrime1479358702841

private theorem ecPrime548815604150666758349 : Nat.Prime 548815604150666758349 := by
  refine fastPratt 548815604150666758349 2 69 [2, 2, 41, 79, 139, 304747892785247] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime79 | exact ecPrime139 | exact ecPrime304747892785247

private theorem ecPrime228182549930378758124345339093 : Nat.Prime 228182549930378758124345339093 := by
  refine fastPratt 228182549930378758124345339093 2 98 [2, 2, 13, 7995629, 548815604150666758349] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime7995629 | exact ecPrime548815604150666758349

public theorem primeLeaf : Nat.Prime 228182549930378758124345339093 := ecPrime228182549930378758124345339093

end TailCertificate.DNew.P0765F0

public theorem TailCertificate.DNew.prime_228182549930378758124345339093 : Nat.Prime 228182549930378758124345339093 := TailCertificate.DNew.P0765F0.primeLeaf

#print axioms TailCertificate.DNew.prime_228182549930378758124345339093


namespace TailCertificate.DNew.P0765F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime94823 : Nat.Prime 94823 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime37567 : Nat.Prime 37567 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime5507 : Nat.Prime 5507 := by norm_num

private theorem ecPrime1200527 : Nat.Prime 1200527 := by
  refine fastPratt 1200527 5 21 [2, 109, 5507] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime109 | exact ecPrime5507

private theorem ecPrime48460173323444587123205247077 : Nat.Prime 48460173323444587123205247077 := by
  refine partialOrder 48460173323444587123205247077 3813496865217286131987532079 1014032847537556 50 [2, 2, 7, 11, 73, 37567, 1200527] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime73 | exact ecPrime37567 | exact ecPrime1200527

private theorem ecPrime1453805199703337613696157412311 : Nat.Prime 1453805199703337613696157412311 := by
  refine fastPratt 1453805199703337613696157412311 3 101 [2, 3, 5, 48460173323444587123205247077] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime48460173323444587123205247077

private theorem ecPrime17445662396440051364353888947733 : Nat.Prime 17445662396440051364353888947733 := by
  refine fastPratt 17445662396440051364353888947733 5 104 [2, 2, 3, 1453805199703337613696157412311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1453805199703337613696157412311

private theorem ecPrime727870019983759395829736677143989953961 : Nat.Prime 727870019983759395829736677143989953961 := by
  refine fastPratt 727870019983759395829736677143989953961 3 130 [2, 2, 2, 5, 11, 94823, 17445662396440051364353888947733] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime94823 | exact ecPrime17445662396440051364353888947733

public theorem primeLeaf : Nat.Prime 727870019983759395829736677143989953961 := ecPrime727870019983759395829736677143989953961

end TailCertificate.DNew.P0765F1

public theorem TailCertificate.DNew.prime_727870019983759395829736677143989953961 : Nat.Prime 727870019983759395829736677143989953961 := TailCertificate.DNew.P0765F1.primeLeaf

#print axioms TailCertificate.DNew.prime_727870019983759395829736677143989953961


namespace TailCertificate.DNew.P0765F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime382933 : Nat.Prime 382933 := by norm_num

private theorem ecPrime6126929 : Nat.Prime 6126929 := by
  refine fastPratt 6126929 3 23 [2, 2, 2, 2, 382933] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime382933

private theorem ecPrime23431 : Nat.Prime 23431 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime38449 : Nat.Prime 38449 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime172681 : Nat.Prime 172681 := by norm_num

private theorem ecPrime40061993 : Nat.Prime 40061993 := by
  refine fastPratt 40061993 3 26 [2, 2, 2, 29, 172681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime172681

private theorem ecPrime80123987 : Nat.Prime 80123987 := by
  refine fastPratt 80123987 2 27 [2, 40061993] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime40061993

private theorem ecPrime1919725310179072859247361491533 : Nat.Prime 1919725310179072859247361491533 := by
  refine partialOrder 1919725310179072859247361491533 1033112585617143896158716970245 4941422230565452 53 [2, 2, 401, 38449, 80123987] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime401 | exact ecPrime38449 | exact ecPrime80123987

private theorem ecPrime89962167485611712330049854216219447 : Nat.Prime 89962167485611712330049854216219447 := by
  refine fastPratt 89962167485611712330049854216219447 5 117 [2, 23431, 1919725310179072859247361491533] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23431 | exact ecPrime1919725310179072859247361491533

private theorem ecPrime4056771742726522914987750571069416193385615681 : Nat.Prime 4056771742726522914987750571069416193385615681 := by
  refine fastPratt 4056771742726522914987750571069416193385615681 6 152 [2, 2, 2, 2, 2, 2, 5, 23, 6126929, 89962167485611712330049854216219447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime6126929 | exact ecPrime89962167485611712330049854216219447

public theorem primeLeaf : Nat.Prime 4056771742726522914987750571069416193385615681 := ecPrime4056771742726522914987750571069416193385615681

end TailCertificate.DNew.P0765F2

public theorem TailCertificate.DNew.prime_4056771742726522914987750571069416193385615681 : Nat.Prime 4056771742726522914987750571069416193385615681 := TailCertificate.DNew.P0765F2.primeLeaf

#print axioms TailCertificate.DNew.prime_4056771742726522914987750571069416193385615681

