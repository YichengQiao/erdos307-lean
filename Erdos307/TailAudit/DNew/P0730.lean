module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0730F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime14249 : Nat.Prime 14249 := by norm_num

private theorem ecPrime5569193153 : Nat.Prime 5569193153 := by
  refine fastPratt 5569193153 3 33 [2, 2, 2, 2, 2, 2, 31, 197, 14249] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime197 | exact ecPrime14249

public theorem primeLeaf : Nat.Prime 5569193153 := ecPrime5569193153

end TailCertificate.DNew.P0730F0

public theorem TailCertificate.DNew.prime_5569193153 : Nat.Prime 5569193153 := TailCertificate.DNew.P0730F0.primeLeaf

#print axioms TailCertificate.DNew.prime_5569193153


namespace TailCertificate.DNew.P0730F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime2273 : Nat.Prime 2273 := by norm_num

private theorem ecPrime3221 : Nat.Prime 3221 := by norm_num

private theorem ecPrime15998694012929 : Nat.Prime 15998694012929 := by
  refine fastPratt 15998694012929 3 44 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 97, 2273, 3221] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime97 | exact ecPrime2273 | exact ecPrime3221

private theorem ecPrime854938210662899903 : Nat.Prime 854938210662899903 := by
  refine fastPratt 854938210662899903 5 60 [2, 7, 11, 347, 15998694012929] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime347 | exact ecPrime15998694012929

public theorem primeLeaf : Nat.Prime 854938210662899903 := ecPrime854938210662899903

end TailCertificate.DNew.P0730F1

public theorem TailCertificate.DNew.prime_854938210662899903 : Nat.Prime 854938210662899903 := TailCertificate.DNew.P0730F1.primeLeaf

#print axioms TailCertificate.DNew.prime_854938210662899903


namespace TailCertificate.DNew.P0730F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime104491 : Nat.Prime 104491 := by norm_num

private theorem ecPrime9433 : Nat.Prime 9433 := by norm_num

private theorem ecPrime94099 : Nat.Prime 94099 := by norm_num

private theorem ecPrime8876358671 : Nat.Prime 8876358671 := by
  refine fastPratt 8876358671 13 34 [2, 5, 9433, 94099] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime9433 | exact ecPrime94099

private theorem ecPrime55649975633487661 : Nat.Prime 55649975633487661 := by
  refine fastPratt 55649975633487661 2 56 [2, 2, 3, 5, 104491, 8876358671] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime104491 | exact ecPrime8876358671

private theorem ecPrime5676297514615741423 : Nat.Prime 5676297514615741423 := by
  refine fastPratt 5676297514615741423 3 63 [2, 3, 17, 55649975633487661] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime55649975633487661

private theorem ecPrime2111582675437055809357 : Nat.Prime 2111582675437055809357 := by
  refine fastPratt 2111582675437055809357 5 71 [2, 2, 3, 31, 5676297514615741423] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime5676297514615741423

public theorem primeLeaf : Nat.Prime 2111582675437055809357 := ecPrime2111582675437055809357

end TailCertificate.DNew.P0730F2

public theorem TailCertificate.DNew.prime_2111582675437055809357 : Nat.Prime 2111582675437055809357 := TailCertificate.DNew.P0730F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2111582675437055809357


namespace TailCertificate.DNew.P0730F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime33413 : Nat.Prime 33413 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime3463 : Nat.Prime 3463 := by norm_num

private theorem ecPrime29411 : Nat.Prime 29411 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime8232251 : Nat.Prime 8232251 := by
  refine fastPratt 8232251 2 23 [2, 5, 5, 5, 13, 17, 149] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime17 | exact ecPrime149

private theorem ecPrime3803299963 : Nat.Prime 3803299963 := by
  refine fastPratt 3803299963 2 32 [2, 3, 7, 11, 8232251] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime8232251

private theorem ecPrime26340970660693862813 : Nat.Prime 26340970660693862813 := by
  refine fastPratt 26340970660693862813 3 65 [2, 2, 17, 3463, 29411, 3803299963] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime3463 | exact ecPrime29411 | exact ecPrime3803299963

private theorem ecPrime7361384951650752818335911502902391848895040116887630736331959 : Nat.Prime 7361384951650752818335911502902391848895040116887630736331959 := by
  refine blsCheck 7361384951650752818335911502902391848895040116887630736331959 4745541855895384481114393979176870469104231831454702982160707 1747939873433927379807147234 1625511712496855506607180663 2409386 1625511712496855506607180662 91 [2, 3, 331, 33413, 26340970660693862813] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime331 | exact ecPrime33413 | exact ecPrime26340970660693862813

public theorem primeLeaf : Nat.Prime 7361384951650752818335911502902391848895040116887630736331959 := ecPrime7361384951650752818335911502902391848895040116887630736331959

end TailCertificate.DNew.P0730F3

public theorem TailCertificate.DNew.prime_7361384951650752818335911502902391848895040116887630736331959 : Nat.Prime 7361384951650752818335911502902391848895040116887630736331959 := TailCertificate.DNew.P0730F3.primeLeaf

#print axioms TailCertificate.DNew.prime_7361384951650752818335911502902391848895040116887630736331959

