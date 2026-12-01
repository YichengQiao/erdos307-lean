module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3371F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime22171 : Nat.Prime 22171 := by norm_num

public theorem primeLeaf : Nat.Prime 22171 := ecPrime22171

end TailCertificate.DNew.P3371F0

public theorem TailCertificate.DNew.prime_22171 : Nat.Prime 22171 := TailCertificate.DNew.P3371F0.primeLeaf

#print axioms TailCertificate.DNew.prime_22171


namespace TailCertificate.DNew.P3371F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1181 : Nat.Prime 1181 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime479 : Nat.Prime 479 := by norm_num

private theorem ecPrime52396853 : Nat.Prime 52396853 := by
  refine fastPratt 52396853 2 26 [2, 2, 23, 29, 41, 479] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime29 | exact ecPrime41 | exact ecPrime479

private theorem ecPrime58018799527231979412887 : Nat.Prime 58018799527231979412887 := by
  refine partialOrder 58018799527231979412887 42520929018677431456291 11262284377526 44 [2, 7, 13, 1181, 52396853] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime1181 | exact ecPrime52396853

public theorem primeLeaf : Nat.Prime 58018799527231979412887 := ecPrime58018799527231979412887

end TailCertificate.DNew.P3371F1

public theorem TailCertificate.DNew.prime_58018799527231979412887 : Nat.Prime 58018799527231979412887 := TailCertificate.DNew.P3371F1.primeLeaf

#print axioms TailCertificate.DNew.prime_58018799527231979412887


namespace TailCertificate.DNew.P3371F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime1277 : Nat.Prime 1277 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime937 : Nat.Prime 937 := by norm_num

private theorem ecPrime1652869 : Nat.Prime 1652869 := by
  refine fastPratt 1652869 2 21 [2, 2, 3, 3, 7, 7, 937] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime937

private theorem ecPrime692836122441389356777490571156803 : Nat.Prime 692836122441389356777490571156803 := by
  refine blsCheck 692836122441389356777490571156803 186979710199188715805143016828801 99874751471734 49164192643965 69457 49164192643964 47 [2, 59, 401, 1277, 1652869] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime401 | exact ecPrime1277 | exact ecPrime1652869

public theorem primeLeaf : Nat.Prime 692836122441389356777490571156803 := ecPrime692836122441389356777490571156803

end TailCertificate.DNew.P3371F2

public theorem TailCertificate.DNew.prime_692836122441389356777490571156803 : Nat.Prime 692836122441389356777490571156803 := TailCertificate.DNew.P3371F2.primeLeaf

#print axioms TailCertificate.DNew.prime_692836122441389356777490571156803


namespace TailCertificate.DNew.P3371F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime857 : Nat.Prime 857 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime158731 : Nat.Prime 158731 := by norm_num

private theorem ecPrime2857159 : Nat.Prime 2857159 := by
  refine fastPratt 2857159 13 22 [2, 3, 3, 158731] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime158731

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime17209 : Nat.Prime 17209 := by norm_num

private theorem ecPrime121529959 : Nat.Prime 121529959 := by
  refine fastPratt 121529959 6 27 [2, 3, 11, 107, 17209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime107 | exact ecPrime17209

private theorem ecPrime6065408772970453510364606850379053359 : Nat.Prime 6065408772970453510364606850379053359 := by
  refine partialOrder 6065408772970453510364606850379053359 4095818401342290546781780588527298340 17259435063982864586 64 [2, 29, 857, 2857159, 121529959] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime857 | exact ecPrime2857159 | exact ecPrime121529959

private theorem ecPrime12331631099596412795550365104360456416609773 : Nat.Prime 12331631099596412795550365104360456416609773 := by
  refine fastPratt 12331631099596412795550365104360456416609773 2 144 [2, 2, 7, 7, 11, 23, 41, 6065408772970453510364606850379053359] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime23 | exact ecPrime41 | exact ecPrime6065408772970453510364606850379053359

private theorem ecPrime5869856403407892490681973789675577254306251949 : Nat.Prime 5869856403407892490681973789675577254306251949 := by
  refine fastPratt 5869856403407892490681973789675577254306251949 2 153 [2, 2, 7, 17, 12331631099596412795550365104360456416609773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime12331631099596412795550365104360456416609773

public theorem primeLeaf : Nat.Prime 5869856403407892490681973789675577254306251949 := ecPrime5869856403407892490681973789675577254306251949

end TailCertificate.DNew.P3371F3

public theorem TailCertificate.DNew.prime_5869856403407892490681973789675577254306251949 : Nat.Prime 5869856403407892490681973789675577254306251949 := TailCertificate.DNew.P3371F3.primeLeaf

#print axioms TailCertificate.DNew.prime_5869856403407892490681973789675577254306251949

