module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3507F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime69677 : Nat.Prime 69677 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime9461 : Nat.Prime 9461 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime59797 : Nat.Prime 59797 := by norm_num

private theorem ecPrime552524281 : Nat.Prime 552524281 := by
  refine fastPratt 552524281 23 30 [2, 2, 2, 3, 5, 7, 11, 59797] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime59797

private theorem ecPrime8531169387186913 : Nat.Prime 8531169387186913 := by
  refine fastPratt 8531169387186913 5 53 [2, 2, 2, 2, 2, 3, 17, 9461, 552524281] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime9461 | exact ecPrime552524281

private theorem ecPrime1188852578782045074203 : Nat.Prime 1188852578782045074203 := by
  refine fastPratt 1188852578782045074203 2 71 [2, 69677, 8531169387186913] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime69677 | exact ecPrime8531169387186913

public theorem primeLeaf : Nat.Prime 1188852578782045074203 := ecPrime1188852578782045074203

end TailCertificate.DNew.P3507F0

public theorem TailCertificate.DNew.prime_1188852578782045074203 : Nat.Prime 1188852578782045074203 := TailCertificate.DNew.P3507F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1188852578782045074203


namespace TailCertificate.DNew.P3507F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime16987 : Nat.Prime 16987 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime6619 : Nat.Prime 6619 := by norm_num

private theorem ecPrime31727 : Nat.Prime 31727 := by norm_num

private theorem ecPrime258101 : Nat.Prime 258101 := by norm_num

private theorem ecPrime1626044143689391 : Nat.Prime 1626044143689391 := by
  refine fastPratt 1626044143689391 3 51 [2, 3, 5, 6619, 31727, 258101] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime6619 | exact ecPrime31727 | exact ecPrime258101

private theorem ecPrime12374482117245554842817 : Nat.Prime 12374482117245554842817 := by
  refine fastPratt 12374482117245554842817 3 74 [2, 2, 2, 2, 2, 2, 7, 16987, 1626044143689391] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime16987 | exact ecPrime1626044143689391

public theorem primeLeaf : Nat.Prime 12374482117245554842817 := ecPrime12374482117245554842817

end TailCertificate.DNew.P3507F1

public theorem TailCertificate.DNew.prime_12374482117245554842817 : Nat.Prime 12374482117245554842817 := TailCertificate.DNew.P3507F1.primeLeaf

#print axioms TailCertificate.DNew.prime_12374482117245554842817


namespace TailCertificate.DNew.P3507F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17539 : Nat.Prime 17539 := by norm_num

private theorem ecPrime936769 : Nat.Prime 936769 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime1292887 : Nat.Prime 1292887 := by
  refine fastPratt 1292887 3 21 [2, 3, 3, 7, 31, 331] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime31 | exact ecPrime331

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime1231 : Nat.Prime 1231 := by norm_num

private theorem ecPrime28701997 : Nat.Prime 28701997 := by
  refine fastPratt 28701997 22 25 [2, 2, 3, 29, 67, 1231] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime67 | exact ecPrime1231

private theorem ecPrime43836555387717850660630950109028952083747180465887108615059887673541597 : Nat.Prime 43836555387717850660630950109028952083747180465887108615059887673541597 := by
  refine blsCheck 43836555387717850660630950109028952083747180465887108615059887673541597 18725348612591142389312375435255676877649392937297597906199399389712066 51214072026743981078677716 48423314082509768159212003 16713130518303430958 48423314082509768159212002 86 [2, 2, 3, 7, 17539, 936769, 1292887, 28701997] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17539 | exact ecPrime936769 | exact ecPrime1292887 | exact ecPrime28701997

public theorem primeLeaf : Nat.Prime 43836555387717850660630950109028952083747180465887108615059887673541597 := ecPrime43836555387717850660630950109028952083747180465887108615059887673541597

end TailCertificate.DNew.P3507F2

public theorem TailCertificate.DNew.prime_43836555387717850660630950109028952083747180465887108615059887673541597 : Nat.Prime 43836555387717850660630950109028952083747180465887108615059887673541597 := TailCertificate.DNew.P3507F2.primeLeaf

#print axioms TailCertificate.DNew.prime_43836555387717850660630950109028952083747180465887108615059887673541597

