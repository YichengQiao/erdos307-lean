module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0902F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime64279 : Nat.Prime 64279 := by norm_num

public theorem primeLeaf : Nat.Prime 64279 := ecPrime64279

end TailCertificate.DNew.P0902F0

public theorem TailCertificate.DNew.prime_64279 : Nat.Prime 64279 := TailCertificate.DNew.P0902F0.primeLeaf

#print axioms TailCertificate.DNew.prime_64279


namespace TailCertificate.DNew.P0902F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime24379 : Nat.Prime 24379 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime787261 : Nat.Prime 787261 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime6043 : Nat.Prime 6043 := by norm_num

private theorem ecPrime96264991 : Nat.Prime 96264991 := by
  refine fastPratt 96264991 3 27 [2, 3, 3, 3, 5, 59, 6043] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime59 | exact ecPrime6043

private theorem ecPrime4547140384779061 : Nat.Prime 4547140384779061 := by
  refine fastPratt 4547140384779061 6 53 [2, 2, 3, 5, 787261, 96264991] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime787261 | exact ecPrime96264991

private theorem ecPrime1475919947655199486176367 : Nat.Prime 1475919947655199486176367 := by
  refine fastPratt 1475919947655199486176367 10 81 [2, 3, 7, 317, 24379, 4547140384779061] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime317 | exact ecPrime24379 | exact ecPrime4547140384779061

public theorem primeLeaf : Nat.Prime 1475919947655199486176367 := ecPrime1475919947655199486176367

end TailCertificate.DNew.P0902F1

public theorem TailCertificate.DNew.prime_1475919947655199486176367 : Nat.Prime 1475919947655199486176367 := TailCertificate.DNew.P0902F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1475919947655199486176367


namespace TailCertificate.DNew.P0902F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime19531 : Nat.Prime 19531 := by norm_num

private theorem ecPrime30233989 : Nat.Prime 30233989 := by
  refine fastPratt 30233989 22 25 [2, 2, 3, 3, 43, 19531] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime19531

private theorem ecPrime1240129263023957874346032959 : Nat.Prime 1240129263023957874346032959 := by
  refine blsCheck 1240129263023957874346032959 703052782191794357896792625 20619580498 8018002879 2916804 8018002878 35 [2, 11, 31, 30233989] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime31 | exact ecPrime30233989

public theorem primeLeaf : Nat.Prime 1240129263023957874346032959 := ecPrime1240129263023957874346032959

end TailCertificate.DNew.P0902F2

public theorem TailCertificate.DNew.prime_1240129263023957874346032959 : Nat.Prime 1240129263023957874346032959 := TailCertificate.DNew.P0902F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1240129263023957874346032959


namespace TailCertificate.DNew.P0902F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime5651 : Nat.Prime 5651 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime877 : Nat.Prime 877 := by norm_num

private theorem ecPrime2787107 : Nat.Prime 2787107 := by
  refine fastPratt 2787107 2 22 [2, 7, 227, 877] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime227 | exact ecPrime877

private theorem ecPrime1123 : Nat.Prime 1123 := by norm_num

private theorem ecPrime1753 : Nat.Prime 1753 := by norm_num

private theorem ecPrime15749 : Nat.Prime 15749 := by norm_num

private theorem ecPrime51637 : Nat.Prime 51637 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime683 : Nat.Prime 683 := by norm_num

private theorem ecPrime6012552817 : Nat.Prime 6012552817 := by
  refine fastPratt 6012552817 5 33 [2, 2, 2, 2, 3, 3, 113, 541, 683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime113 | exact ecPrime541 | exact ecPrime683

private theorem ecPrime476499709788873660966421 : Nat.Prime 476499709788873660966421 := by
  refine partialOrder 476499709788873660966421 118200593131005198000975 1082259507060 40 [2, 2, 3, 3, 5, 6012552817] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime6012552817

private theorem ecPrime74759153336122286209818237064473901703327 : Nat.Prime 74759153336122286209818237064473901703327 := by
  refine fastPratt 74759153336122286209818237064473901703327 5 136 [2, 7, 7, 1123, 1753, 15749, 51637, 476499709788873660966421] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1123 | exact ecPrime1753 | exact ecPrime15749 | exact ecPrime51637 | exact ecPrime476499709788873660966421

private theorem ecPrime73002042808979860942169759449083651752046296713156019 : Nat.Prime 73002042808979860942169759449083651752046296713156019 := by
  refine fastPratt 73002042808979860942169759449083651752046296713156019 2 176 [2, 31, 5651, 2787107, 74759153336122286209818237064473901703327] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime5651 | exact ecPrime2787107 | exact ecPrime74759153336122286209818237064473901703327

public theorem primeLeaf : Nat.Prime 73002042808979860942169759449083651752046296713156019 := ecPrime73002042808979860942169759449083651752046296713156019

end TailCertificate.DNew.P0902F3

public theorem TailCertificate.DNew.prime_73002042808979860942169759449083651752046296713156019 : Nat.Prime 73002042808979860942169759449083651752046296713156019 := TailCertificate.DNew.P0902F3.primeLeaf

#print axioms TailCertificate.DNew.prime_73002042808979860942169759449083651752046296713156019

