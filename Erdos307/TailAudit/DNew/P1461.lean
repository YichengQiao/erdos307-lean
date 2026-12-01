module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1461F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11587 : Nat.Prime 11587 := by norm_num

private theorem ecPrime3823711 : Nat.Prime 3823711 := by
  refine fastPratt 3823711 11 22 [2, 3, 5, 11, 11587] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime11587

private theorem ecPrime1252297098322348307114551 : Nat.Prime 1252297098322348307114551 := by
  refine blsCheck 1252297098322348307114551 992122072794009862577633 4014896550 3385737161 77688 3385737160 32 [2, 3, 5, 5, 7, 3823711] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime3823711

private theorem ecPrime27550536163091662756520123 : Nat.Prime 27550536163091662756520123 := by
  refine fastPratt 27550536163091662756520123 2 85 [2, 11, 1252297098322348307114551] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime1252297098322348307114551

public theorem primeLeaf : Nat.Prime 27550536163091662756520123 := ecPrime27550536163091662756520123

end TailCertificate.DNew.P1461F0

public theorem TailCertificate.DNew.prime_27550536163091662756520123 : Nat.Prime 27550536163091662756520123 := TailCertificate.DNew.P1461F0.primeLeaf

#print axioms TailCertificate.DNew.prime_27550536163091662756520123


namespace TailCertificate.DNew.P1461F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime809 : Nat.Prime 809 := by norm_num

private theorem ecPrime276589 : Nat.Prime 276589 := by norm_num

private theorem ecPrime8527 : Nat.Prime 8527 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime21407 : Nat.Prime 21407 := by norm_num

private theorem ecPrime1798189 : Nat.Prime 1798189 := by
  refine fastPratt 1798189 14 21 [2, 2, 3, 7, 21407] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime21407

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime5171 : Nat.Prime 5171 := by norm_num

private theorem ecPrime3888593 : Nat.Prime 3888593 := by
  refine fastPratt 3888593 3 22 [2, 2, 2, 2, 47, 5171] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime5171

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3121 : Nat.Prime 3121 := by norm_num

private theorem ecPrime5827 : Nat.Prime 5827 := by norm_num

private theorem ecPrime6183262781 : Nat.Prime 6183262781 := by
  refine fastPratt 6183262781 7 33 [2, 2, 5, 17, 3121, 5827] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime3121 | exact ecPrime5827

private theorem ecPrime2441904018563475342281543994226722891986654942764551411503085604861739 : Nat.Prime 2441904018563475342281543994226722891986654942764551411503085604861739 := by
  refine blsCheck 2441904018563475342281543994226722891986654942764551411503085604861739 722400247425473795290249014179012635622313657387985329320807790584285 14009588858210390529258823562 11825689094519887872308199429 12441645111310 11825689094519887872308199428 94 [2, 19, 8527, 1798189, 3888593, 6183262781] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime8527 | exact ecPrime1798189 | exact ecPrime3888593 | exact ecPrime6183262781

private theorem ecPrime1411901906462556186827927358449225414987281623073604149501236753205515949295281577 : Nat.Prime 1411901906462556186827927358449225414987281623073604149501236753205515949295281577 := by
  refine fastPratt 1411901906462556186827927358449225414987281623073604149501236753205515949295281577 3 270 [2, 2, 2, 17, 19, 809, 276589, 2441904018563475342281543994226722891986654942764551411503085604861739] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime19 | exact ecPrime809 | exact ecPrime276589 | exact ecPrime2441904018563475342281543994226722891986654942764551411503085604861739

public theorem primeLeaf : Nat.Prime 1411901906462556186827927358449225414987281623073604149501236753205515949295281577 := ecPrime1411901906462556186827927358449225414987281623073604149501236753205515949295281577

end TailCertificate.DNew.P1461F1

public theorem TailCertificate.DNew.prime_1411901906462556186827927358449225414987281623073604149501236753205515949295281577 : Nat.Prime 1411901906462556186827927358449225414987281623073604149501236753205515949295281577 := TailCertificate.DNew.P1461F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1411901906462556186827927358449225414987281623073604149501236753205515949295281577

