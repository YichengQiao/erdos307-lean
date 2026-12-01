module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2519F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime800477 : Nat.Prime 800477 := by norm_num

public theorem primeLeaf : Nat.Prime 800477 := ecPrime800477

end TailCertificate.DNew.P2519F0

public theorem TailCertificate.DNew.prime_800477 : Nat.Prime 800477 := TailCertificate.DNew.P2519F0.primeLeaf

#print axioms TailCertificate.DNew.prime_800477


namespace TailCertificate.DNew.P2519F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime12983 : Nat.Prime 12983 := by norm_num

private theorem ecPrime8335087 : Nat.Prime 8335087 := by
  refine fastPratt 8335087 3 23 [2, 3, 107, 12983] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime107 | exact ecPrime12983

public theorem primeLeaf : Nat.Prime 8335087 := ecPrime8335087

end TailCertificate.DNew.P2519F1

public theorem TailCertificate.DNew.prime_8335087 : Nat.Prime 8335087 := TailCertificate.DNew.P2519F1.primeLeaf

#print axioms TailCertificate.DNew.prime_8335087


namespace TailCertificate.DNew.P2519F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime25423 : Nat.Prime 25423 := by norm_num

private theorem ecPrime22372241 : Nat.Prime 22372241 := by
  refine fastPratt 22372241 3 25 [2, 2, 2, 2, 5, 11, 25423] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime25423

public theorem primeLeaf : Nat.Prime 22372241 := ecPrime22372241

end TailCertificate.DNew.P2519F2

public theorem TailCertificate.DNew.prime_22372241 : Nat.Prime 22372241 := TailCertificate.DNew.P2519F2.primeLeaf

#print axioms TailCertificate.DNew.prime_22372241


namespace TailCertificate.DNew.P2519F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime90059 : Nat.Prime 90059 := by norm_num

private theorem ecPrime3782479 : Nat.Prime 3782479 := by
  refine fastPratt 3782479 3 22 [2, 3, 7, 90059] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime90059

private theorem ecPrime2619306187837 : Nat.Prime 2619306187837 := by
  refine fastPratt 2619306187837 5 42 [2, 2, 3, 13, 23, 193, 3782479] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime23 | exact ecPrime193 | exact ecPrime3782479

public theorem primeLeaf : Nat.Prime 2619306187837 := ecPrime2619306187837

end TailCertificate.DNew.P2519F3

public theorem TailCertificate.DNew.prime_2619306187837 : Nat.Prime 2619306187837 := TailCertificate.DNew.P2519F3.primeLeaf

#print axioms TailCertificate.DNew.prime_2619306187837


namespace TailCertificate.DNew.P2519F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime183437 : Nat.Prime 183437 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime653 : Nat.Prime 653 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime47119 : Nat.Prime 47119 := by norm_num

private theorem ecPrime374313337 : Nat.Prime 374313337 := by
  refine fastPratt 374313337 10 29 [2, 2, 2, 3, 331, 47119] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime331 | exact ecPrime47119

private theorem ecPrime488853218123 : Nat.Prime 488853218123 := by
  refine fastPratt 488853218123 2 39 [2, 653, 374313337] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime653 | exact ecPrime374313337

private theorem ecPrime255181379860207 : Nat.Prime 255181379860207 := by
  refine fastPratt 255181379860207 5 48 [2, 3, 3, 29, 488853218123] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime488853218123

private theorem ecPrime93619413554833582919 : Nat.Prime 93619413554833582919 := by
  refine fastPratt 93619413554833582919 17 67 [2, 183437, 255181379860207] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime183437 | exact ecPrime255181379860207

private theorem ecPrime14042912033225037437851 : Nat.Prime 14042912033225037437851 := by
  refine fastPratt 14042912033225037437851 2 74 [2, 3, 5, 5, 93619413554833582919] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime93619413554833582919

public theorem primeLeaf : Nat.Prime 14042912033225037437851 := ecPrime14042912033225037437851

end TailCertificate.DNew.P2519F4

public theorem TailCertificate.DNew.prime_14042912033225037437851 : Nat.Prime 14042912033225037437851 := TailCertificate.DNew.P2519F4.primeLeaf

#print axioms TailCertificate.DNew.prime_14042912033225037437851


namespace TailCertificate.DNew.P2519F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime8513 : Nat.Prime 8513 := by norm_num

private theorem ecPrime135173 : Nat.Prime 135173 := by norm_num

private theorem ecPrime1622077 : Nat.Prime 1622077 := by
  refine fastPratt 1622077 2 21 [2, 2, 3, 135173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime135173

private theorem ecPrime562678598682749 : Nat.Prime 562678598682749 := by
  refine fastPratt 562678598682749 2 49 [2, 2, 61, 167, 8513, 1622077] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime167 | exact ecPrime8513 | exact ecPrime1622077

private theorem ecPrime4501428789461993 : Nat.Prime 4501428789461993 := by
  refine fastPratt 4501428789461993 3 52 [2, 2, 2, 562678598682749] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime562678598682749

private theorem ecPrime112252995596318755281640205509920031916493815632236157188901 : Nat.Prime 112252995596318755281640205509920031916493815632236157188901 := by
  refine blsCheck 112252995596318755281640205509920031916493815632236157188901 70631867613723518980047538732471539367126113633554699023930 1578651076464320945100 1353485651007210292739 45042826917702556 1353485651007210292738 71 [2, 2, 3, 5, 5, 7, 167, 4501428789461993] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime167 | exact ecPrime4501428789461993

public theorem primeLeaf : Nat.Prime 112252995596318755281640205509920031916493815632236157188901 := ecPrime112252995596318755281640205509920031916493815632236157188901

end TailCertificate.DNew.P2519F5

public theorem TailCertificate.DNew.prime_112252995596318755281640205509920031916493815632236157188901 : Nat.Prime 112252995596318755281640205509920031916493815632236157188901 := TailCertificate.DNew.P2519F5.primeLeaf

#print axioms TailCertificate.DNew.prime_112252995596318755281640205509920031916493815632236157188901

