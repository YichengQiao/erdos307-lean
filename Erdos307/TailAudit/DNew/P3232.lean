module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3232F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime36191 : Nat.Prime 36191 := by norm_num

public theorem primeLeaf : Nat.Prime 36191 := ecPrime36191

end TailCertificate.DNew.P3232F0

public theorem TailCertificate.DNew.prime_36191 : Nat.Prime 36191 := TailCertificate.DNew.P3232F0.primeLeaf

#print axioms TailCertificate.DNew.prime_36191


namespace TailCertificate.DNew.P3232F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime523 : Nat.Prime 523 := by norm_num

private theorem ecPrime12987137 : Nat.Prime 12987137 := by
  refine fastPratt 12987137 3 24 [2, 2, 2, 2, 2, 2, 2, 2, 97, 523] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime97 | exact ecPrime523

public theorem primeLeaf : Nat.Prime 12987137 := ecPrime12987137

end TailCertificate.DNew.P3232F1

public theorem TailCertificate.DNew.prime_12987137 : Nat.Prime 12987137 := TailCertificate.DNew.P3232F1.primeLeaf

#print axioms TailCertificate.DNew.prime_12987137


namespace TailCertificate.DNew.P3232F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime1061 : Nat.Prime 1061 := by norm_num

private theorem ecPrime57427 : Nat.Prime 57427 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime290861 : Nat.Prime 290861 := by norm_num

private theorem ecPrime20941993 : Nat.Prime 20941993 := by
  refine fastPratt 20941993 5 25 [2, 2, 2, 3, 3, 290861] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime290861

private theorem ecPrime5109846293 : Nat.Prime 5109846293 := by
  refine fastPratt 5109846293 2 33 [2, 2, 61, 20941993] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime20941993

private theorem ecPrime439446781199 : Nat.Prime 439446781199 := by
  refine fastPratt 439446781199 19 39 [2, 43, 5109846293] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime5109846293

private theorem ecPrime165281586246239079451914358695698169641370007 : Nat.Prime 165281586246239079451914358695698169641370007 := by
  refine partialOrder 165281586246239079451914358695698169641370007 34294000303506673139989711499608394958612094 132353877817644116598796182 87 [2, 3, 13, 127, 499, 1061, 57427, 439446781199] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime127 | exact ecPrime499 | exact ecPrime1061 | exact ecPrime57427 | exact ecPrime439446781199

public theorem primeLeaf : Nat.Prime 165281586246239079451914358695698169641370007 := ecPrime165281586246239079451914358695698169641370007

end TailCertificate.DNew.P3232F2

public theorem TailCertificate.DNew.prime_165281586246239079451914358695698169641370007 : Nat.Prime 165281586246239079451914358695698169641370007 := TailCertificate.DNew.P3232F2.primeLeaf

#print axioms TailCertificate.DNew.prime_165281586246239079451914358695698169641370007


namespace TailCertificate.DNew.P3232F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime619 : Nat.Prime 619 := by norm_num

private theorem ecPrime2281 : Nat.Prime 2281 := by norm_num

private theorem ecPrime24001 : Nat.Prime 24001 := by norm_num

private theorem ecPrime39847 : Nat.Prime 39847 := by norm_num

private theorem ecPrime1434493 : Nat.Prime 1434493 := by
  refine fastPratt 1434493 2 21 [2, 2, 3, 3, 39847] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime39847

private theorem ecPrime206575598959 : Nat.Prime 206575598959 := by
  refine fastPratt 206575598959 3 38 [2, 3, 24001, 1434493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime24001 | exact ecPrime1434493

private theorem ecPrime8395034706152922287013394312030737372718637019799945763047 : Nat.Prime 8395034706152922287013394312030737372718637019799945763047 := by
  refine blsCheck 8395034706152922287013394312030737372718637019799945763047 3138425527945070897331751028233039672980380253261557979208 6725376310615021670058 889983883825157965525 185604848216389 889983883825157965524 73 [2, 3, 3, 3, 7, 61, 619, 2281, 206575598959] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime61 | exact ecPrime619 | exact ecPrime2281 | exact ecPrime206575598959

public theorem primeLeaf : Nat.Prime 8395034706152922287013394312030737372718637019799945763047 := ecPrime8395034706152922287013394312030737372718637019799945763047

end TailCertificate.DNew.P3232F3

public theorem TailCertificate.DNew.prime_8395034706152922287013394312030737372718637019799945763047 : Nat.Prime 8395034706152922287013394312030737372718637019799945763047 := TailCertificate.DNew.P3232F3.primeLeaf

#print axioms TailCertificate.DNew.prime_8395034706152922287013394312030737372718637019799945763047

