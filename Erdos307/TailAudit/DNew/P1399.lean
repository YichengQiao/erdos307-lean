module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1399F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime677 : Nat.Prime 677 := by norm_num

private theorem ecPrime5779 : Nat.Prime 5779 := by norm_num

private theorem ecPrime3380298913 : Nat.Prime 3380298913 := by
  refine fastPratt 3380298913 5 32 [2, 2, 2, 2, 2, 3, 3, 3, 677, 5779] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime677 | exact ecPrime5779

public theorem primeLeaf : Nat.Prime 3380298913 := ecPrime3380298913

end TailCertificate.DNew.P1399F0

public theorem TailCertificate.DNew.prime_3380298913 : Nat.Prime 3380298913 := TailCertificate.DNew.P1399F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3380298913


namespace TailCertificate.DNew.P1399F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime30491 : Nat.Prime 30491 := by norm_num

private theorem ecPrime4634633 : Nat.Prime 4634633 := by
  refine fastPratt 4634633 3 23 [2, 2, 2, 19, 30491] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime30491

private theorem ecPrime5153711897 : Nat.Prime 5153711897 := by
  refine fastPratt 5153711897 3 33 [2, 2, 2, 139, 4634633] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime139 | exact ecPrime4634633

private theorem ecPrime1056376942375679 : Nat.Prime 1056376942375679 := by
  refine fastPratt 1056376942375679 7 50 [2, 7, 11, 11, 11, 11, 5153711897] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime5153711897

public theorem primeLeaf : Nat.Prime 1056376942375679 := ecPrime1056376942375679

end TailCertificate.DNew.P1399F1

public theorem TailCertificate.DNew.prime_1056376942375679 : Nat.Prime 1056376942375679 := TailCertificate.DNew.P1399F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1056376942375679


namespace TailCertificate.DNew.P1399F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime45587 : Nat.Prime 45587 := by norm_num

private theorem ecPrime31573 : Nat.Prime 31573 := by norm_num

private theorem ecPrime107719 : Nat.Prime 107719 := by norm_num

private theorem ecPrime54416191793 : Nat.Prime 54416191793 := by
  refine fastPratt 54416191793 3 36 [2, 2, 2, 2, 31573, 107719] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31573 | exact ecPrime107719

private theorem ecPrime24806709352674911 : Nat.Prime 24806709352674911 := by
  refine fastPratt 24806709352674911 7 55 [2, 5, 45587, 54416191793] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime45587 | exact ecPrime54416191793

public theorem primeLeaf : Nat.Prime 24806709352674911 := ecPrime24806709352674911

end TailCertificate.DNew.P1399F2

public theorem TailCertificate.DNew.prime_24806709352674911 : Nat.Prime 24806709352674911 := TailCertificate.DNew.P1399F2.primeLeaf

#print axioms TailCertificate.DNew.prime_24806709352674911


namespace TailCertificate.DNew.P1399F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime192539 : Nat.Prime 192539 := by norm_num

private theorem ecPrime1611936509 : Nat.Prime 1611936509 := by
  refine fastPratt 1611936509 2 31 [2, 2, 7, 13, 23, 192539] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime23 | exact ecPrime192539

private theorem ecPrime12895492073 : Nat.Prime 12895492073 := by
  refine fastPratt 12895492073 3 34 [2, 2, 2, 1611936509] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1611936509

private theorem ecPrime246893939699630190041317423459241 : Nat.Prime 246893939699630190041317423459241 := by
  refine blsCheck 246893939699630190041317423459241 81073449451182923444652551749178 207875332216760 110187960300219 5713 110187960300218 48 [2, 2, 2, 5, 13, 31, 12895492073] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime31 | exact ecPrime12895492073

public theorem primeLeaf : Nat.Prime 246893939699630190041317423459241 := ecPrime246893939699630190041317423459241

end TailCertificate.DNew.P1399F3

public theorem TailCertificate.DNew.prime_246893939699630190041317423459241 : Nat.Prime 246893939699630190041317423459241 := TailCertificate.DNew.P1399F3.primeLeaf

#print axioms TailCertificate.DNew.prime_246893939699630190041317423459241


namespace TailCertificate.DNew.P1399F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime71707 : Nat.Prime 71707 := by norm_num

private theorem ecPrime3229 : Nat.Prime 3229 := by norm_num

private theorem ecPrime2531537 : Nat.Prime 2531537 := by
  refine fastPratt 2531537 3 22 [2, 2, 2, 2, 7, 7, 3229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime3229

private theorem ecPrime409892728407152386059706780507463 : Nat.Prime 409892728407152386059706780507463 := by
  refine blsCheck 409892728407152386059706780507463 62924554783831190225407984418764 195688179704402 171218735520925 10703 171218735520924 48 [2, 7, 7, 11, 71707, 2531537] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime71707 | exact ecPrime2531537

public theorem primeLeaf : Nat.Prime 409892728407152386059706780507463 := ecPrime409892728407152386059706780507463

end TailCertificate.DNew.P1399F4

public theorem TailCertificate.DNew.prime_409892728407152386059706780507463 : Nat.Prime 409892728407152386059706780507463 := TailCertificate.DNew.P1399F4.primeLeaf

#print axioms TailCertificate.DNew.prime_409892728407152386059706780507463

