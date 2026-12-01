module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3518F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime4643 : Nat.Prime 4643 := by norm_num

private theorem ecPrime339151 : Nat.Prime 339151 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime2336743 : Nat.Prime 2336743 := by
  refine fastPratt 2336743 5 22 [2, 3, 3, 3, 109, 397] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime109 | exact ecPrime397

private theorem ecPrime9346973 : Nat.Prime 9346973 := by
  refine fastPratt 9346973 2 24 [2, 2, 2336743] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2336743

private theorem ecPrime147184736189624891 : Nat.Prime 147184736189624891 := by
  refine fastPratt 147184736189624891 2 58 [2, 5, 4643, 339151, 9346973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime4643 | exact ecPrime339151 | exact ecPrime9346973

private theorem ecPrime883108417137749347 : Nat.Prime 883108417137749347 := by
  refine fastPratt 883108417137749347 5 60 [2, 3, 147184736189624891] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime147184736189624891

public theorem primeLeaf : Nat.Prime 883108417137749347 := ecPrime883108417137749347

end TailCertificate.DNew.P3518F0

public theorem TailCertificate.DNew.prime_883108417137749347 : Nat.Prime 883108417137749347 := TailCertificate.DNew.P3518F0.primeLeaf

#print axioms TailCertificate.DNew.prime_883108417137749347


namespace TailCertificate.DNew.P3518F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime6607 : Nat.Prime 6607 := by norm_num

private theorem ecPrime6151 : Nat.Prime 6151 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime73673 : Nat.Prime 73673 := by norm_num

private theorem ecPrime1915499 : Nat.Prime 1915499 := by
  refine fastPratt 1915499 2 21 [2, 13, 73673] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime73673

private theorem ecPrime1083965560109 : Nat.Prime 1083965560109 := by
  refine fastPratt 1083965560109 2 40 [2, 2, 23, 6151, 1915499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime6151 | exact ecPrime1915499

private theorem ecPrime121258000743705759483857 : Nat.Prime 121258000743705759483857 := by
  refine fastPratt 121258000743705759483857 3 77 [2, 2, 2, 2, 23, 139, 331, 6607, 1083965560109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime139 | exact ecPrime331 | exact ecPrime6607 | exact ecPrime1083965560109

public theorem primeLeaf : Nat.Prime 121258000743705759483857 := ecPrime121258000743705759483857

end TailCertificate.DNew.P3518F1

public theorem TailCertificate.DNew.prime_121258000743705759483857 : Nat.Prime 121258000743705759483857 := TailCertificate.DNew.P3518F1.primeLeaf

#print axioms TailCertificate.DNew.prime_121258000743705759483857


namespace TailCertificate.DNew.P3518F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime613 : Nat.Prime 613 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime75017 : Nat.Prime 75017 := by norm_num

private theorem ecPrime2850647 : Nat.Prime 2850647 := by
  refine fastPratt 2850647 5 22 [2, 19, 75017] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime75017

private theorem ecPrime57012941 : Nat.Prime 57012941 := by
  refine fastPratt 57012941 2 26 [2, 2, 5, 2850647] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime2850647

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime10079 : Nat.Prime 10079 := by norm_num

private theorem ecPrime223822337201 : Nat.Prime 223822337201 := by
  refine fastPratt 223822337201 12 38 [2, 2, 2, 2, 5, 5, 7, 7, 11, 103, 10079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime103 | exact ecPrime10079

private theorem ecPrime42973888742593 : Nat.Prime 42973888742593 := by
  refine fastPratt 42973888742593 5 46 [2, 2, 2, 2, 2, 2, 3, 223822337201] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime223822337201

private theorem ecPrime5596485146306978204764247618555695990563125621457754842716071219694634389 : Nat.Prime 5596485146306978204764247618555695990563125621457754842716071219694634389 := by
  refine blsCheck 5596485146306978204764247618555695990563125621457754842716071219694634389 4066651431596649779751417999226263832684849604798436713482400132555908464 33188433037712139196580088505564 7941427947451688456455245288075 5080914178 7941427947451688456455245288074 105 [2, 2, 17, 23, 71, 199, 613, 57012941, 42973888742593] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime23 | exact ecPrime71 | exact ecPrime199 | exact ecPrime613 | exact ecPrime57012941 | exact ecPrime42973888742593

public theorem primeLeaf : Nat.Prime 5596485146306978204764247618555695990563125621457754842716071219694634389 := ecPrime5596485146306978204764247618555695990563125621457754842716071219694634389

end TailCertificate.DNew.P3518F2

public theorem TailCertificate.DNew.prime_5596485146306978204764247618555695990563125621457754842716071219694634389 : Nat.Prime 5596485146306978204764247618555695990563125621457754842716071219694634389 := TailCertificate.DNew.P3518F2.primeLeaf

#print axioms TailCertificate.DNew.prime_5596485146306978204764247618555695990563125621457754842716071219694634389

