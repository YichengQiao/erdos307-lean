module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3130F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime6983 : Nat.Prime 6983 := by norm_num

private theorem ecPrime2066969 : Nat.Prime 2066969 := by
  refine fastPratt 2066969 3 21 [2, 2, 2, 37, 6983] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime6983

private theorem ecPrime3646133317 : Nat.Prime 3646133317 := by
  refine fastPratt 3646133317 2 32 [2, 2, 3, 3, 7, 7, 2066969] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime2066969

public theorem primeLeaf : Nat.Prime 3646133317 := ecPrime3646133317

end TailCertificate.DNew.P3130F0

public theorem TailCertificate.DNew.prime_3646133317 : Nat.Prime 3646133317 := TailCertificate.DNew.P3130F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3646133317


namespace TailCertificate.DNew.P3130F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3217 : Nat.Prime 3217 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime138829 : Nat.Prime 138829 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime727 : Nat.Prime 727 := by norm_num

private theorem ecPrime950161 : Nat.Prime 950161 := by norm_num

private theorem ecPrime169928693563 : Nat.Prime 169928693563 := by
  refine fastPratt 169928693563 2 38 [2, 3, 41, 727, 950161] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime727 | exact ecPrime950161

private theorem ecPrime1019572161379 : Nat.Prime 1019572161379 := by
  refine fastPratt 1019572161379 3 40 [2, 3, 169928693563] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime169928693563

private theorem ecPrime401711431583327 : Nat.Prime 401711431583327 := by
  refine fastPratt 401711431583327 5 49 [2, 197, 1019572161379] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime197 | exact ecPrime1019572161379

private theorem ecPrime334615178011690224499 : Nat.Prime 334615178011690224499 := by
  refine fastPratt 334615178011690224499 2 69 [2, 3, 138829, 401711431583327] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime138829 | exact ecPrime401711431583327

private theorem ecPrime4305828110654429808853133 : Nat.Prime 4305828110654429808853133 := by
  refine fastPratt 4305828110654429808853133 2 82 [2, 2, 3217, 334615178011690224499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3217 | exact ecPrime334615178011690224499

public theorem primeLeaf : Nat.Prime 4305828110654429808853133 := ecPrime4305828110654429808853133

end TailCertificate.DNew.P3130F1

public theorem TailCertificate.DNew.prime_4305828110654429808853133 : Nat.Prime 4305828110654429808853133 := TailCertificate.DNew.P3130F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4305828110654429808853133


namespace TailCertificate.DNew.P3130F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime1549 : Nat.Prime 1549 := by norm_num

private theorem ecPrime15497 : Nat.Prime 15497 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime5431 : Nat.Prime 5431 := by norm_num

private theorem ecPrime828727153 : Nat.Prime 828727153 := by
  refine fastPratt 828727153 10 30 [2, 2, 2, 2, 3, 11, 17, 17, 5431] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime17 | exact ecPrime5431

private theorem ecPrime7019 : Nat.Prime 7019 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime4153 : Nat.Prime 4153 := by norm_num

private theorem ecPrime5481961 : Nat.Prime 5481961 := by
  refine fastPratt 5481961 17 23 [2, 2, 2, 3, 5, 11, 4153] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime4153

private theorem ecPrime1846938444433 : Nat.Prime 1846938444433 := by
  refine fastPratt 1846938444433 17 41 [2, 2, 2, 2, 3, 7019, 5481961] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7019 | exact ecPrime5481961

private theorem ecPrime1536736813171242505195671117999837276421825578586816544463290657245010742293 : Nat.Prime 1536736813171242505195671117999837276421825578586816544463290657245010742293 := by
  refine blsCheck 1536736813171242505195671117999837276421825578586816544463290657245010742293 18202106153721950343955626566393308928188080917140744124566774337596195379 14255904137338307184073327454036 7664038812270772675042825477233 7561534925824 7664038812270772675042825477232 104 [2, 2, 97, 1549, 15497, 828727153, 1846938444433] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime97 | exact ecPrime1549 | exact ecPrime15497 | exact ecPrime828727153 | exact ecPrime1846938444433

public theorem primeLeaf : Nat.Prime 1536736813171242505195671117999837276421825578586816544463290657245010742293 := ecPrime1536736813171242505195671117999837276421825578586816544463290657245010742293

end TailCertificate.DNew.P3130F2

public theorem TailCertificate.DNew.prime_1536736813171242505195671117999837276421825578586816544463290657245010742293 : Nat.Prime 1536736813171242505195671117999837276421825578586816544463290657245010742293 := TailCertificate.DNew.P3130F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1536736813171242505195671117999837276421825578586816544463290657245010742293

