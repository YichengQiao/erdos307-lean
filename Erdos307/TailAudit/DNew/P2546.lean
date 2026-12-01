module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2546F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime22349 : Nat.Prime 22349 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime2657 : Nat.Prime 2657 := by norm_num

private theorem ecPrime101231701 : Nat.Prime 101231701 := by
  refine fastPratt 101231701 6 27 [2, 2, 3, 5, 5, 127, 2657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime127 | exact ecPrime2657

private theorem ecPrime199767804468235403 : Nat.Prime 199767804468235403 := by
  refine fastPratt 199767804468235403 2 58 [2, 7, 7, 17, 53, 22349, 101231701] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime53 | exact ecPrime22349 | exact ecPrime101231701

public theorem primeLeaf : Nat.Prime 199767804468235403 := ecPrime199767804468235403

end TailCertificate.DNew.P2546F0

public theorem TailCertificate.DNew.prime_199767804468235403 : Nat.Prime 199767804468235403 := TailCertificate.DNew.P2546F0.primeLeaf

#print axioms TailCertificate.DNew.prime_199767804468235403


namespace TailCertificate.DNew.P2546F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime55259 : Nat.Prime 55259 := by norm_num

private theorem ecPrime129953 : Nat.Prime 129953 := by norm_num

private theorem ecPrime51253685615516733799 : Nat.Prime 51253685615516733799 := by
  refine partialOrder 51253685615516733799 746389448427344347 43086436962 36 [2, 3, 55259, 129953] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime55259 | exact ecPrime129953

private theorem ecPrime119318580112922956284073 : Nat.Prime 119318580112922956284073 := by
  refine fastPratt 119318580112922956284073 5 77 [2, 2, 2, 3, 97, 51253685615516733799] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime97 | exact ecPrime51253685615516733799

public theorem primeLeaf : Nat.Prime 119318580112922956284073 := ecPrime119318580112922956284073

end TailCertificate.DNew.P2546F1

public theorem TailCertificate.DNew.prime_119318580112922956284073 : Nat.Prime 119318580112922956284073 := TailCertificate.DNew.P2546F1.primeLeaf

#print axioms TailCertificate.DNew.prime_119318580112922956284073


namespace TailCertificate.DNew.P2546F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime607 : Nat.Prime 607 := by norm_num

private theorem ecPrime617 : Nat.Prime 617 := by norm_num

private theorem ecPrime1019 : Nat.Prime 1019 := by norm_num

private theorem ecPrime1033 : Nat.Prime 1033 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime42187 : Nat.Prime 42187 := by norm_num

private theorem ecPrime17212297 : Nat.Prime 17212297 := by
  refine fastPratt 17212297 15 25 [2, 2, 2, 3, 17, 42187] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime42187

private theorem ecPrime103273783 : Nat.Prime 103273783 := by
  refine fastPratt 103273783 3 27 [2, 3, 17212297] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17212297

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime237929 : Nat.Prime 237929 := by norm_num

private theorem ecPrime428748059 : Nat.Prime 428748059 := by
  refine fastPratt 428748059 2 29 [2, 17, 53, 237929] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime53 | exact ecPrime237929

private theorem ecPrime23152395187 : Nat.Prime 23152395187 := by
  refine fastPratt 23152395187 5 35 [2, 3, 3, 3, 428748059] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime428748059

private theorem ecPrime2983079619829925453904806335966071763781045148295042615803026086717 : Nat.Prime 2983079619829925453904806335966071763781045148295042615803026086717 := by
  refine blsCheck 2983079619829925453904806335966071763781045148295042615803026086717 1344635311014713614530370886014886996397995498227824244937417379930 11311380698002924971748400050476 10210193592510044856467017612277 23314 10210193592510044856467017612276 104 [2, 2, 3, 607, 617, 1019, 1033, 103273783, 23152395187] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime607 | exact ecPrime617 | exact ecPrime1019 | exact ecPrime1033 | exact ecPrime103273783 | exact ecPrime23152395187

public theorem primeLeaf : Nat.Prime 2983079619829925453904806335966071763781045148295042615803026086717 := ecPrime2983079619829925453904806335966071763781045148295042615803026086717

end TailCertificate.DNew.P2546F2

public theorem TailCertificate.DNew.prime_2983079619829925453904806335966071763781045148295042615803026086717 : Nat.Prime 2983079619829925453904806335966071763781045148295042615803026086717 := TailCertificate.DNew.P2546F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2983079619829925453904806335966071763781045148295042615803026086717

