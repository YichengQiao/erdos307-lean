module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1016F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime433 : Nat.Prime 433 := by norm_num

private theorem ecPrime13681 : Nat.Prime 13681 := by norm_num

private theorem ecPrime2902697771 : Nat.Prime 2902697771 := by
  refine fastPratt 2902697771 6 32 [2, 5, 7, 7, 433, 13681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime433 | exact ecPrime13681

public theorem primeLeaf : Nat.Prime 2902697771 := ecPrime2902697771

end TailCertificate.DNew.P1016F0

public theorem TailCertificate.DNew.prime_2902697771 : Nat.Prime 2902697771 := TailCertificate.DNew.P1016F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2902697771


namespace TailCertificate.DNew.P1016F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime463 : Nat.Prime 463 := by norm_num

private theorem ecPrime30558001 : Nat.Prime 30558001 := by
  refine fastPratt 30558001 7 25 [2, 2, 2, 2, 3, 5, 5, 5, 11, 463] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime463

private theorem ecPrime125152501143190825597 : Nat.Prime 125152501143190825597 := by
  refine partialOrder 125152501143190825597 17785624720119152656 534276089484 39 [2, 2, 3, 31, 47, 30558001] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime47 | exact ecPrime30558001

public theorem primeLeaf : Nat.Prime 125152501143190825597 := ecPrime125152501143190825597

end TailCertificate.DNew.P1016F1

public theorem TailCertificate.DNew.prime_125152501143190825597 : Nat.Prime 125152501143190825597 := TailCertificate.DNew.P1016F1.primeLeaf

#print axioms TailCertificate.DNew.prime_125152501143190825597


namespace TailCertificate.DNew.P1016F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime881 : Nat.Prime 881 := by norm_num

private theorem ecPrime1487 : Nat.Prime 1487 := by norm_num

private theorem ecPrime69709 : Nat.Prime 69709 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime520607 : Nat.Prime 520607 := by norm_num

private theorem ecPrime153631125701 : Nat.Prime 153631125701 := by
  refine fastPratt 153631125701 3 38 [2, 2, 5, 5, 13, 227, 520607] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime227 | exact ecPrime520607

private theorem ecPrime306488650392165373235041759 : Nat.Prime 306488650392165373235041759 := by
  refine partialOrder 306488650392165373235041759 257324887748479112908212196 360418620894546 49 [2, 3, 17, 23, 153631125701] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime23 | exact ecPrime153631125701

private theorem ecPrime1511415550351444653404344759485919436479 : Nat.Prime 1511415550351444653404344759485919436479 := by
  refine fastPratt 1511415550351444653404344759485919436479 3 131 [2, 3, 3, 3, 881, 1487, 69709, 306488650392165373235041759] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime881 | exact ecPrime1487 | exact ecPrime69709 | exact ecPrime306488650392165373235041759

public theorem primeLeaf : Nat.Prime 1511415550351444653404344759485919436479 := ecPrime1511415550351444653404344759485919436479

end TailCertificate.DNew.P1016F2

public theorem TailCertificate.DNew.prime_1511415550351444653404344759485919436479 : Nat.Prime 1511415550351444653404344759485919436479 := TailCertificate.DNew.P1016F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1511415550351444653404344759485919436479


namespace TailCertificate.DNew.P1016F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1399 : Nat.Prime 1399 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime2393 : Nat.Prime 2393 := by norm_num

private theorem ecPrime1713389 : Nat.Prime 1713389 := by
  refine fastPratt 1713389 2 21 [2, 2, 179, 2393] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime179 | exact ecPrime2393

private theorem ecPrime4794062423 : Nat.Prime 4794062423 := by
  refine fastPratt 4794062423 5 33 [2, 1399, 1713389] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1399 | exact ecPrime1713389

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1381 : Nat.Prime 1381 := by norm_num

private theorem ecPrime52289 : Nat.Prime 52289 := by norm_num

private theorem ecPrime6498999811 : Nat.Prime 6498999811 := by
  refine fastPratt 6498999811 2 33 [2, 3, 3, 5, 1381, 52289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1381 | exact ecPrime52289

private theorem ecPrime974849971651 : Nat.Prime 974849971651 := by
  refine fastPratt 974849971651 2 40 [2, 3, 5, 5, 6498999811] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime6498999811

private theorem ecPrime76837932490173519273666526472067347833933 : Nat.Prime 76837932490173519273666526472067347833933 := by
  refine partialOrder 76837932490173519273666526472067347833933 3541195249066016202833836244829044127361 56081899405856092444476 76 [2, 2, 3, 4794062423, 974849971651] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4794062423 | exact ecPrime974849971651

public theorem primeLeaf : Nat.Prime 76837932490173519273666526472067347833933 := ecPrime76837932490173519273666526472067347833933

end TailCertificate.DNew.P1016F3

public theorem TailCertificate.DNew.prime_76837932490173519273666526472067347833933 : Nat.Prime 76837932490173519273666526472067347833933 := TailCertificate.DNew.P1016F3.primeLeaf

#print axioms TailCertificate.DNew.prime_76837932490173519273666526472067347833933

