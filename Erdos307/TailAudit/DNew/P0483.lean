module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0483F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime750287 : Nat.Prime 750287 := by norm_num

private theorem ecPrime22280522753 : Nat.Prime 22280522753 := by
  refine fastPratt 22280522753 3 35 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 29, 750287] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime750287

public theorem primeLeaf : Nat.Prime 22280522753 := ecPrime22280522753

end TailCertificate.DNew.P0483F0

public theorem TailCertificate.DNew.prime_22280522753 : Nat.Prime 22280522753 := TailCertificate.DNew.P0483F0.primeLeaf

#print axioms TailCertificate.DNew.prime_22280522753


namespace TailCertificate.DNew.P0483F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime2663 : Nat.Prime 2663 := by norm_num

private theorem ecPrime900409 : Nat.Prime 900409 := by norm_num

private theorem ecPrime105502723349 : Nat.Prime 105502723349 := by
  refine fastPratt 105502723349 2 37 [2, 2, 11, 2663, 900409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime2663 | exact ecPrime900409

private theorem ecPrime33172696838126764750621696733 : Nat.Prime 33172696838126764750621696733 := by
  refine blsCheck 33172696838126764750621696733 14668645369698987288105228717 2954076253772 1021477299809 3801 1021477299808 42 [2, 2, 7, 105502723349] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime105502723349

public theorem primeLeaf : Nat.Prime 33172696838126764750621696733 := ecPrime33172696838126764750621696733

end TailCertificate.DNew.P0483F1

public theorem TailCertificate.DNew.prime_33172696838126764750621696733 : Nat.Prime 33172696838126764750621696733 := TailCertificate.DNew.P0483F1.primeLeaf

#print axioms TailCertificate.DNew.prime_33172696838126764750621696733


namespace TailCertificate.DNew.P0483F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime621893 : Nat.Prime 621893 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime1247563 : Nat.Prime 1247563 := by
  refine fastPratt 1247563 2 21 [2, 3, 3, 3, 3, 3, 17, 151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime151

private theorem ecPrime4848029819 : Nat.Prime 4848029819 := by
  refine fastPratt 4848029819 2 33 [2, 29, 67, 1247563] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime67 | exact ecPrime1247563

private theorem ecPrime2495652443899812294523427480497 : Nat.Prime 2495652443899812294523427480497 := by
  refine partialOrder 2495652443899812294523427480497 278566906494808074077626455836 144717878794913616 58 [2, 2, 2, 2, 3, 621893, 4848029819] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime621893 | exact ecPrime4848029819

public theorem primeLeaf : Nat.Prime 2495652443899812294523427480497 := ecPrime2495652443899812294523427480497

end TailCertificate.DNew.P0483F2

public theorem TailCertificate.DNew.prime_2495652443899812294523427480497 : Nat.Prime 2495652443899812294523427480497 := TailCertificate.DNew.P0483F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2495652443899812294523427480497


namespace TailCertificate.DNew.P0483F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime3733 : Nat.Prime 3733 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime72931 : Nat.Prime 72931 := by norm_num

private theorem ecPrime100644781 : Nat.Prime 100644781 := by
  refine fastPratt 100644781 2 27 [2, 2, 3, 5, 23, 72931] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime72931

private theorem ecPrime265249119035939 : Nat.Prime 265249119035939 := by
  refine fastPratt 265249119035939 2 48 [2, 353, 3733, 100644781] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime353 | exact ecPrime3733 | exact ecPrime100644781

private theorem ecPrime60203497915383330684954130923949244629 : Nat.Prime 60203497915383330684954130923949244629 := by
  refine blsCheck 60203497915383330684954130923949244629 2065918627679985612421497224892539604 1760193153922491204 759109345022278681 19 759109345022278680 61 [2, 2, 3, 7, 79, 265249119035939] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime79 | exact ecPrime265249119035939

public theorem primeLeaf : Nat.Prime 60203497915383330684954130923949244629 := ecPrime60203497915383330684954130923949244629

end TailCertificate.DNew.P0483F3

public theorem TailCertificate.DNew.prime_60203497915383330684954130923949244629 : Nat.Prime 60203497915383330684954130923949244629 := TailCertificate.DNew.P0483F3.primeLeaf

#print axioms TailCertificate.DNew.prime_60203497915383330684954130923949244629

