module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3194F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime2069 : Nat.Prime 2069 := by norm_num

private theorem ecPrime451873 : Nat.Prime 451873 := by norm_num

private theorem ecPrime34342349 : Nat.Prime 34342349 := by
  refine fastPratt 34342349 2 26 [2, 2, 19, 451873] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime451873

private theorem ecPrime32141563797280513 : Nat.Prime 32141563797280513 := by
  refine fastPratt 32141563797280513 5 55 [2, 2, 2, 2, 2, 2, 2, 2, 3, 19, 31, 2069, 34342349] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime31 | exact ecPrime2069 | exact ecPrime34342349

public theorem primeLeaf : Nat.Prime 32141563797280513 := ecPrime32141563797280513

end TailCertificate.DNew.P3194F0

public theorem TailCertificate.DNew.prime_32141563797280513 : Nat.Prime 32141563797280513 := TailCertificate.DNew.P3194F0.primeLeaf

#print axioms TailCertificate.DNew.prime_32141563797280513


namespace TailCertificate.DNew.P3194F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime1187 : Nat.Prime 1187 := by norm_num

private theorem ecPrime7219 : Nat.Prime 7219 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime110807 : Nat.Prime 110807 := by norm_num

private theorem ecPrime364998259 : Nat.Prime 364998259 := by
  refine fastPratt 364998259 2 29 [2, 3, 3, 3, 61, 110807] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime110807

private theorem ecPrime16526887126422059301587 : Nat.Prime 16526887126422059301587 := by
  refine fastPratt 16526887126422059301587 2 74 [2, 7, 37, 101, 101, 1187, 7219, 364998259] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime37 | exact ecPrime101 | exact ecPrime1187 | exact ecPrime7219 | exact ecPrime364998259

public theorem primeLeaf : Nat.Prime 16526887126422059301587 := ecPrime16526887126422059301587

end TailCertificate.DNew.P3194F1

public theorem TailCertificate.DNew.prime_16526887126422059301587 : Nat.Prime 16526887126422059301587 := TailCertificate.DNew.P3194F1.primeLeaf

#print axioms TailCertificate.DNew.prime_16526887126422059301587


namespace TailCertificate.DNew.P3194F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime344423 : Nat.Prime 344423 := by norm_num

private theorem ecPrime2066539 : Nat.Prime 2066539 := by
  refine fastPratt 2066539 2 21 [2, 3, 344423] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime344423

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime4391 : Nat.Prime 4391 := by norm_num

private theorem ecPrime38289521 : Nat.Prime 38289521 := by
  refine fastPratt 38289521 3 26 [2, 2, 2, 2, 5, 109, 4391] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime109 | exact ecPrime4391

private theorem ecPrime18838444333 : Nat.Prime 18838444333 := by
  refine fastPratt 18838444333 2 35 [2, 2, 3, 41, 38289521] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime38289521

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime526291 : Nat.Prime 526291 := by norm_num

private theorem ecPrime39998117 : Nat.Prime 39998117 := by
  refine fastPratt 39998117 2 26 [2, 2, 19, 526291] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime526291

private theorem ecPrime26638745923 : Nat.Prime 26638745923 := by
  refine fastPratt 26638745923 3 35 [2, 3, 3, 37, 39998117] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime39998117

private theorem ecPrime1131536113997353601294364504267492871799047044225243320728910643043 : Nat.Prime 1131536113997353601294364504267492871799047044225243320728910643043 := by
  refine blsCheck 1131536113997353601294364504267492871799047044225243320728910643043 88554527535813624027033739206445981762821452096877797384207570681 6222338995205297667539061006 4050222454871814045172490837 29225441695 4050222454871814045172490836 93 [2, 3, 2066539, 18838444333, 26638745923] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2066539 | exact ecPrime18838444333 | exact ecPrime26638745923

public theorem primeLeaf : Nat.Prime 1131536113997353601294364504267492871799047044225243320728910643043 := ecPrime1131536113997353601294364504267492871799047044225243320728910643043

end TailCertificate.DNew.P3194F2

public theorem TailCertificate.DNew.prime_1131536113997353601294364504267492871799047044225243320728910643043 : Nat.Prime 1131536113997353601294364504267492871799047044225243320728910643043 := TailCertificate.DNew.P3194F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1131536113997353601294364504267492871799047044225243320728910643043

