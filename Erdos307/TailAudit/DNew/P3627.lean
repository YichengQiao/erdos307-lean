module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3627F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime1697 : Nat.Prime 1697 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime877 : Nat.Prime 877 := by norm_num

private theorem ecPrime2521 : Nat.Prime 2521 := by norm_num

private theorem ecPrime66247916989 : Nat.Prime 66247916989 := by
  refine fastPratt 66247916989 2 36 [2, 2, 3, 11, 227, 877, 2521] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime227 | exact ecPrime877 | exact ecPrime2521

private theorem ecPrime264991667957 : Nat.Prime 264991667957 := by
  refine fastPratt 264991667957 2 38 [2, 2, 66247916989] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime66247916989

private theorem ecPrime3061889227688189588480583830248273875803 : Nat.Prime 3061889227688189588480583830248273875803 := by
  refine blsCheck 3061889227688189588480583830248273875803 2720320000886816011336235210179641683720 3195503254876644074 2731386096580833547 299 2731386096580833546 62 [2, 11, 17, 19, 1697, 264991667957] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime17 | exact ecPrime19 | exact ecPrime1697 | exact ecPrime264991667957

public theorem primeLeaf : Nat.Prime 3061889227688189588480583830248273875803 := ecPrime3061889227688189588480583830248273875803

end TailCertificate.DNew.P3627F0

public theorem TailCertificate.DNew.prime_3061889227688189588480583830248273875803 : Nat.Prime 3061889227688189588480583830248273875803 := TailCertificate.DNew.P3627F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3061889227688189588480583830248273875803


namespace TailCertificate.DNew.P3627F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime18199 : Nat.Prime 18199 := by norm_num

private theorem ecPrime79602427 : Nat.Prime 79602427 := by
  refine fastPratt 79602427 2 27 [2, 3, 3, 3, 3, 3, 3, 3, 18199] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime18199

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime52147 : Nat.Prime 52147 := by norm_num

private theorem ecPrime610328489 : Nat.Prime 610328489 := by
  refine fastPratt 610328489 3 30 [2, 2, 2, 7, 11, 19, 52147] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime19 | exact ecPrime52147

private theorem ecPrime35983 : Nat.Prime 35983 := by norm_num

private theorem ecPrime5757281 : Nat.Prime 5757281 := by
  refine fastPratt 5757281 3 23 [2, 2, 2, 2, 2, 5, 35983] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime35983

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime69457 : Nat.Prime 69457 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime1277 : Nat.Prime 1277 := by norm_num

private theorem ecPrime8387 : Nat.Prime 8387 := by norm_num

private theorem ecPrime104532599445790250800932227 : Nat.Prime 104532599445790250800932227 := by
  refine blsCheck 104532599445790250800932227 75421015143276083339849570 878236318 763779685 135527979 763779684 30 [2, 41, 1277, 8387] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime1277 | exact ecPrime8387

private theorem ecPrime337135020956200172691744157539774727 : Nat.Prime 337135020956200172691744157539774727 := by
  refine fastPratt 337135020956200172691744157539774727 3 119 [2, 3, 71, 109, 69457, 104532599445790250800932227] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime109 | exact ecPrime69457 | exact ecPrime104532599445790250800932227

private theorem ecPrime1348540083824800690766976630159098909 : Nat.Prime 1348540083824800690766976630159098909 := by
  refine fastPratt 1348540083824800690766976630159098909 2 121 [2, 2, 337135020956200172691744157539774727] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime337135020956200172691744157539774727

private theorem ecPrime10481297673162958666748446473349659619973679151 : Nat.Prime 10481297673162958666748446473349659619973679151 := by
  refine fastPratt 10481297673162958666748446473349659619973679151 6 153 [2, 3, 3, 3, 5, 5, 5757281, 1348540083824800690766976630159098909] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime5757281 | exact ecPrime1348540083824800690766976630159098909

private theorem ecPrime10907481208133927221478608937705602542383385530683494557084831419261 : Nat.Prime 10907481208133927221478608937705602542383385530683494557084831419261 := by
  refine fastPratt 10907481208133927221478608937705602542383385530683494557084831419261 2 223 [2, 2, 3, 3, 5, 7, 17, 79602427, 610328489, 10481297673162958666748446473349659619973679151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime17 | exact ecPrime79602427 | exact ecPrime610328489 | exact ecPrime10481297673162958666748446473349659619973679151

public theorem primeLeaf : Nat.Prime 10907481208133927221478608937705602542383385530683494557084831419261 := ecPrime10907481208133927221478608937705602542383385530683494557084831419261

end TailCertificate.DNew.P3627F1

public theorem TailCertificate.DNew.prime_10907481208133927221478608937705602542383385530683494557084831419261 : Nat.Prime 10907481208133927221478608937705602542383385530683494557084831419261 := TailCertificate.DNew.P3627F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10907481208133927221478608937705602542383385530683494557084831419261

