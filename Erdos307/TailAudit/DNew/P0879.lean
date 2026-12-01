module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0879F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime2099 : Nat.Prime 2099 := by norm_num

private theorem ecPrime1994051 : Nat.Prime 1994051 := by
  refine fastPratt 1994051 2 21 [2, 5, 5, 19, 2099] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime2099

private theorem ecPrime957144481 : Nat.Prime 957144481 := by
  refine fastPratt 957144481 11 30 [2, 2, 2, 2, 2, 3, 5, 1994051] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1994051

public theorem primeLeaf : Nat.Prime 957144481 := ecPrime957144481

end TailCertificate.DNew.P0879F0

public theorem TailCertificate.DNew.prime_957144481 : Nat.Prime 957144481 := TailCertificate.DNew.P0879F0.primeLeaf

#print axioms TailCertificate.DNew.prime_957144481


namespace TailCertificate.DNew.P0879F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1019 : Nat.Prime 1019 := by norm_num

private theorem ecPrime3671 : Nat.Prime 3671 := by norm_num

private theorem ecPrime3889 : Nat.Prime 3889 := by norm_num

private theorem ecPrime3724229852417 : Nat.Prime 3724229852417 := by
  refine fastPratt 3724229852417 3 42 [2, 2, 2, 2, 2, 2, 2, 2, 1019, 3671, 3889] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1019 | exact ecPrime3671 | exact ecPrime3889

public theorem primeLeaf : Nat.Prime 3724229852417 := ecPrime3724229852417

end TailCertificate.DNew.P0879F1

public theorem TailCertificate.DNew.prime_3724229852417 : Nat.Prime 3724229852417 := TailCertificate.DNew.P0879F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3724229852417


namespace TailCertificate.DNew.P0879F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime22247 : Nat.Prime 22247 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime883073 : Nat.Prime 883073 := by norm_num

private theorem ecPrime222534397 : Nat.Prime 222534397 := by
  refine fastPratt 222534397 2 28 [2, 2, 3, 3, 7, 883073] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime883073

private theorem ecPrime20918233319 : Nat.Prime 20918233319 := by
  refine fastPratt 20918233319 7 35 [2, 47, 222534397] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime222534397

private theorem ecPrime93251364052821164046865840810706972983 : Nat.Prime 93251364052821164046865840810706972983 := by
  refine blsCheck 93251364052821164046865840810706972983 45573156596221578974174161337829497196 75389605736942466 8746460839150765 16407 8746460839150764 57 [2, 3, 3, 3, 3, 22247, 20918233319] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime22247 | exact ecPrime20918233319

public theorem primeLeaf : Nat.Prime 93251364052821164046865840810706972983 := ecPrime93251364052821164046865840810706972983

end TailCertificate.DNew.P0879F2

public theorem TailCertificate.DNew.prime_93251364052821164046865840810706972983 : Nat.Prime 93251364052821164046865840810706972983 := TailCertificate.DNew.P0879F2.primeLeaf

#print axioms TailCertificate.DNew.prime_93251364052821164046865840810706972983


namespace TailCertificate.DNew.P0879F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7703 : Nat.Prime 7703 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime1747 : Nat.Prime 1747 := by norm_num

private theorem ecPrime8539337 : Nat.Prime 8539337 := by
  refine fastPratt 8539337 5 24 [2, 2, 2, 13, 47, 1747] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime47 | exact ecPrime1747

private theorem ecPrime28549 : Nat.Prime 28549 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime6323 : Nat.Prime 6323 := by norm_num

private theorem ecPrime1340477 : Nat.Prime 1340477 := by
  refine fastPratt 1340477 2 21 [2, 2, 53, 6323] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime6323

private theorem ecPrime8042863 : Nat.Prime 8042863 := by
  refine fastPratt 8042863 6 23 [2, 3, 1340477] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1340477

private theorem ecPrime2123315833 : Nat.Prime 2123315833 := by
  refine fastPratt 2123315833 13 31 [2, 2, 2, 3, 11, 8042863] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime8042863

private theorem ecPrime1091133786893707 : Nat.Prime 1091133786893707 := by
  refine fastPratt 1091133786893707 5 50 [2, 3, 3, 28549, 2123315833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime28549 | exact ecPrime2123315833

private theorem ecPrime4792357736204909346656683911744058332007727929 : Nat.Prime 4792357736204909346656683911744058332007727929 := by
  refine partialOrder 4792357736204909346656683911744058332007727929 1667439890847490709979237003521060760085381817 1722555789331584683619625848 91 [2, 2, 2, 3, 7703, 8539337, 1091133786893707] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7703 | exact ecPrime8539337 | exact ecPrime1091133786893707

public theorem primeLeaf : Nat.Prime 4792357736204909346656683911744058332007727929 := ecPrime4792357736204909346656683911744058332007727929

end TailCertificate.DNew.P0879F3

public theorem TailCertificate.DNew.prime_4792357736204909346656683911744058332007727929 : Nat.Prime 4792357736204909346656683911744058332007727929 := TailCertificate.DNew.P0879F3.primeLeaf

#print axioms TailCertificate.DNew.prime_4792357736204909346656683911744058332007727929

