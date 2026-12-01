module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0236F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime449 : Nat.Prime 449 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime165178121 : Nat.Prime 165178121 := by
  refine fastPratt 165178121 3 28 [2, 2, 2, 5, 17, 449, 541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime449 | exact ecPrime541

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3407 : Nat.Prime 3407 := by norm_num

private theorem ecPrime9721 : Nat.Prime 9721 := by norm_num

private theorem ecPrime463672259 : Nat.Prime 463672259 := by
  refine fastPratt 463672259 6 29 [2, 7, 3407, 9721] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime3407 | exact ecPrime9721

private theorem ecPrime1684947275031797459 : Nat.Prime 1684947275031797459 := by
  refine fastPratt 1684947275031797459 2 61 [2, 11, 165178121, 463672259] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime165178121 | exact ecPrime463672259

public theorem primeLeaf : Nat.Prime 1684947275031797459 := ecPrime1684947275031797459

end TailCertificate.DNew.P0236F0

public theorem TailCertificate.DNew.prime_1684947275031797459 : Nat.Prime 1684947275031797459 := TailCertificate.DNew.P0236F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1684947275031797459


namespace TailCertificate.DNew.P0236F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime349 : Nat.Prime 349 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime587 : Nat.Prime 587 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime577 : Nat.Prime 577 := by norm_num

private theorem ecPrime1055911 : Nat.Prime 1055911 := by
  refine fastPratt 1055911 12 21 [2, 3, 5, 61, 577] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime61 | exact ecPrime577

private theorem ecPrime2247466438883 : Nat.Prime 2247466438883 := by
  refine fastPratt 2247466438883 2 42 [2, 7, 7, 37, 587, 1055911] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime37 | exact ecPrime587 | exact ecPrime1055911

private theorem ecPrime364089563099047 : Nat.Prime 364089563099047 := by
  refine fastPratt 364089563099047 6 49 [2, 3, 3, 3, 3, 2247466438883] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2247466438883

private theorem ecPrime9148842541552853017 : Nat.Prime 9148842541552853017 := by
  refine fastPratt 9148842541552853017 5 63 [2, 2, 2, 3, 3, 349, 364089563099047] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime349 | exact ecPrime364089563099047

private theorem ecPrime430800697596640742864497 : Nat.Prime 430800697596640742864497 := by
  refine fastPratt 430800697596640742864497 10 79 [2, 2, 2, 2, 3, 3, 3, 109, 9148842541552853017] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime109 | exact ecPrime9148842541552853017

private theorem ecPrime10339216742319377828747929 : Nat.Prime 10339216742319377828747929 := by
  refine fastPratt 10339216742319377828747929 7 84 [2, 2, 2, 3, 430800697596640742864497] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime430800697596640742864497

public theorem primeLeaf : Nat.Prime 10339216742319377828747929 := ecPrime10339216742319377828747929

end TailCertificate.DNew.P0236F1

public theorem TailCertificate.DNew.prime_10339216742319377828747929 : Nat.Prime 10339216742319377828747929 := TailCertificate.DNew.P0236F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10339216742319377828747929


namespace TailCertificate.DNew.P0236F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime264091 : Nat.Prime 264091 := by norm_num

private theorem ecPrime1584547 : Nat.Prime 1584547 := by
  refine fastPratt 1584547 2 21 [2, 3, 264091] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime264091

private theorem ecPrime9221 : Nat.Prime 9221 := by norm_num

private theorem ecPrime2821627 : Nat.Prime 2821627 := by
  refine fastPratt 2821627 2 22 [2, 3, 3, 17, 9221] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime9221

private theorem ecPrime67719049 : Nat.Prime 67719049 := by
  refine fastPratt 67719049 7 27 [2, 2, 2, 3, 2821627] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2821627

private theorem ecPrime51732343484932840152263557 : Nat.Prime 51732343484932840152263557 := by
  refine partialOrder 51732343484932840152263557 620859252544017667818456 21890019250903812 55 [2, 2, 3, 17, 1584547, 67719049] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime1584547 | exact ecPrime67719049

public theorem primeLeaf : Nat.Prime 51732343484932840152263557 := ecPrime51732343484932840152263557

end TailCertificate.DNew.P0236F2

public theorem TailCertificate.DNew.prime_51732343484932840152263557 : Nat.Prime 51732343484932840152263557 := TailCertificate.DNew.P0236F2.primeLeaf

#print axioms TailCertificate.DNew.prime_51732343484932840152263557


namespace TailCertificate.DNew.P0236F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime33487 : Nat.Prime 33487 := by norm_num

private theorem ecPrime54583811 : Nat.Prime 54583811 := by
  refine fastPratt 54583811 2 26 [2, 5, 163, 33487] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime163 | exact ecPrime33487

private theorem ecPrime1746681953 : Nat.Prime 1746681953 := by
  refine fastPratt 1746681953 3 31 [2, 2, 2, 2, 2, 54583811] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime54583811

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime7583 : Nat.Prime 7583 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime4549 : Nat.Prime 4549 := by norm_num

private theorem ecPrime7141931 : Nat.Prime 7141931 := by
  refine fastPratt 7141931 2 23 [2, 5, 157, 4549] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime157 | exact ecPrime4549

private theorem ecPrime550454418824773 : Nat.Prime 550454418824773 := by
  refine fastPratt 550454418824773 5 49 [2, 2, 3, 7, 11, 11, 7583, 7141931] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime7583 | exact ecPrime7141931

private theorem ecPrime596786277974027046327063828141075730359504791 : Nat.Prime 596786277974027046327063828141075730359504791 := by
  refine partialOrder 596786277974027046327063828141075730359504791 151882545356065997162740783249688069782995472 1547964766889638494158887090 91 [2, 5, 7, 23, 1746681953, 550454418824773] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime23 | exact ecPrime1746681953 | exact ecPrime550454418824773

public theorem primeLeaf : Nat.Prime 596786277974027046327063828141075730359504791 := ecPrime596786277974027046327063828141075730359504791

end TailCertificate.DNew.P0236F3

public theorem TailCertificate.DNew.prime_596786277974027046327063828141075730359504791 : Nat.Prime 596786277974027046327063828141075730359504791 := TailCertificate.DNew.P0236F3.primeLeaf

#print axioms TailCertificate.DNew.prime_596786277974027046327063828141075730359504791

