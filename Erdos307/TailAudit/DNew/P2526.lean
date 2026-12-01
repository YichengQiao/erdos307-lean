module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2526F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime75209 : Nat.Prime 75209 := by norm_num

private theorem ecPrime34746559 : Nat.Prime 34746559 := by
  refine fastPratt 34746559 3 26 [2, 3, 7, 11, 75209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime75209

public theorem primeLeaf : Nat.Prime 34746559 := ecPrime34746559

end TailCertificate.DNew.P2526F0

public theorem TailCertificate.DNew.prime_34746559 : Nat.Prime 34746559 := TailCertificate.DNew.P2526F0.primeLeaf

#print axioms TailCertificate.DNew.prime_34746559


namespace TailCertificate.DNew.P2526F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime577279 : Nat.Prime 577279 := by norm_num

private theorem ecPrime170705350162252920062192197 : Nat.Prime 170705350162252920062192197 := by
  refine blsCheck 170705350162252920062192197 72939619184097596700112903 47459261148 39263387303 75788 39263387302 36 [2, 2, 3, 13, 17, 31, 577279] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime17 | exact ecPrime31 | exact ecPrime577279

public theorem primeLeaf : Nat.Prime 170705350162252920062192197 := ecPrime170705350162252920062192197

end TailCertificate.DNew.P2526F1

public theorem TailCertificate.DNew.prime_170705350162252920062192197 : Nat.Prime 170705350162252920062192197 := TailCertificate.DNew.P2526F1.primeLeaf

#print axioms TailCertificate.DNew.prime_170705350162252920062192197


namespace TailCertificate.DNew.P2526F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime370247 : Nat.Prime 370247 := by norm_num

private theorem ecPrime175497079 : Nat.Prime 175497079 := by
  refine fastPratt 175497079 3 28 [2, 3, 79, 370247] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime79 | exact ecPrime370247

private theorem ecPrime35801404117 : Nat.Prime 35801404117 := by
  refine fastPratt 35801404117 2 36 [2, 2, 3, 17, 175497079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime175497079

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime2657 : Nat.Prime 2657 := by norm_num

private theorem ecPrime324997 : Nat.Prime 324997 := by norm_num

private theorem ecPrime24143936130841 : Nat.Prime 24143936130841 := by
  refine fastPratt 24143936130841 11 45 [2, 2, 2, 3, 5, 233, 2657, 324997] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime233 | exact ecPrime2657 | exact ecPrime324997

private theorem ecPrime1448636167850461 : Nat.Prime 1448636167850461 := by
  refine fastPratt 1448636167850461 11 51 [2, 2, 3, 5, 24143936130841] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime24143936130841

private theorem ecPrime5801733208322882419452173548240348952014908398317134011661799397124556775773 : Nat.Prime 5801733208322882419452173548240348952014908398317134011661799397124556775773 := by
  refine blsCheck 5801733208322882419452173548240348952014908398317134011661799397124556775773 5671829930616275981352285202994678571194679374352107950771192714810272196285 11824811620927384226750529636 5514079664454800420924655383 41492470355867612454 5514079664454800420924655382 94 [2, 2, 3, 19, 35801404117, 1448636167850461] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime35801404117 | exact ecPrime1448636167850461

public theorem primeLeaf : Nat.Prime 5801733208322882419452173548240348952014908398317134011661799397124556775773 := ecPrime5801733208322882419452173548240348952014908398317134011661799397124556775773

end TailCertificate.DNew.P2526F2

public theorem TailCertificate.DNew.prime_5801733208322882419452173548240348952014908398317134011661799397124556775773 : Nat.Prime 5801733208322882419452173548240348952014908398317134011661799397124556775773 := TailCertificate.DNew.P2526F2.primeLeaf

#print axioms TailCertificate.DNew.prime_5801733208322882419452173548240348952014908398317134011661799397124556775773

