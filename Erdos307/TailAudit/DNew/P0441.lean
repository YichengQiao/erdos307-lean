module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0441F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime18443 : Nat.Prime 18443 := by norm_num

private theorem ecPrime14754401 : Nat.Prime 14754401 := by
  refine fastPratt 14754401 3 24 [2, 2, 2, 2, 2, 5, 5, 18443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime18443

private theorem ecPrime29508803 : Nat.Prime 29508803 := by
  refine fastPratt 29508803 2 25 [2, 14754401] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime14754401

public theorem primeLeaf : Nat.Prime 29508803 := ecPrime29508803

end TailCertificate.DNew.P0441F0

public theorem TailCertificate.DNew.prime_29508803 : Nat.Prime 29508803 := TailCertificate.DNew.P0441F0.primeLeaf

#print axioms TailCertificate.DNew.prime_29508803


namespace TailCertificate.DNew.P0441F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime2657 : Nat.Prime 2657 := by norm_num

private theorem ecPrime5623301371 : Nat.Prime 5623301371 := by
  refine fastPratt 5623301371 3 33 [2, 3, 5, 19, 47, 79, 2657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19 | exact ecPrime47 | exact ecPrime79 | exact ecPrime2657

private theorem ecPrime54037474183007056351894747 : Nat.Prime 54037474183007056351894747 := by
  refine blsCheck 54037474183007056351894747 27610227199766585043486889 2597965233402 16200121057 8 16200121056 42 [2, 3, 7, 11, 5623301371] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime5623301371

public theorem primeLeaf : Nat.Prime 54037474183007056351894747 := ecPrime54037474183007056351894747

end TailCertificate.DNew.P0441F1

public theorem TailCertificate.DNew.prime_54037474183007056351894747 : Nat.Prime 54037474183007056351894747 := TailCertificate.DNew.P0441F1.primeLeaf

#print axioms TailCertificate.DNew.prime_54037474183007056351894747


namespace TailCertificate.DNew.P0441F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime325343 : Nat.Prime 325343 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime4337 : Nat.Prime 4337 := by norm_num

private theorem ecPrime22727 : Nat.Prime 22727 := by norm_num

private theorem ecPrime193373 : Nat.Prime 193373 := by norm_num

private theorem ecPrime26391815164687011313 : Nat.Prime 26391815164687011313 := by
  refine fastPratt 26391815164687011313 22 65 [2, 2, 2, 2, 3, 7, 13, 317, 4337, 22727, 193373] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime317 | exact ecPrime4337 | exact ecPrime22727 | exact ecPrime193373

private theorem ecPrime15422847769683911998060648811956412742677649362135642206885803094555230766289 : Nat.Prime 15422847769683911998060648811956412742677649362135642206885803094555230766289 := by
  refine blsCheck 15422847769683911998060648811956412742677649362135642206885803094555230766289 10392132058571147698506981938672846984707731206616316583488697704987903720554 2126815032373320118796361002864 1777090794929993743173972767723 3409613323373721 1777090794929993743173972767722 101 [2, 2, 2, 2, 113, 137, 325343, 26391815164687011313] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime113 | exact ecPrime137 | exact ecPrime325343 | exact ecPrime26391815164687011313

public theorem primeLeaf : Nat.Prime 15422847769683911998060648811956412742677649362135642206885803094555230766289 := ecPrime15422847769683911998060648811956412742677649362135642206885803094555230766289

end TailCertificate.DNew.P0441F2

public theorem TailCertificate.DNew.prime_15422847769683911998060648811956412742677649362135642206885803094555230766289 : Nat.Prime 15422847769683911998060648811956412742677649362135642206885803094555230766289 := TailCertificate.DNew.P0441F2.primeLeaf

#print axioms TailCertificate.DNew.prime_15422847769683911998060648811956412742677649362135642206885803094555230766289

