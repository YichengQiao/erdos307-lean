module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1493F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime509 : Nat.Prime 509 := by norm_num

private theorem ecPrime3329 : Nat.Prime 3329 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime739 : Nat.Prime 739 := by norm_num

private theorem ecPrime991 : Nat.Prime 991 := by norm_num

private theorem ecPrime87881881 : Nat.Prime 87881881 := by
  refine fastPratt 87881881 7 27 [2, 2, 2, 3, 5, 739, 991] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime739 | exact ecPrime991

private theorem ecPrime585117563699 : Nat.Prime 585117563699 := by
  refine fastPratt 585117563699 2 40 [2, 3329, 87881881] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3329 | exact ecPrime87881881

private theorem ecPrime1786949039536747 : Nat.Prime 1786949039536747 := by
  refine fastPratt 1786949039536747 2 51 [2, 3, 509, 585117563699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime509 | exact ecPrime585117563699

public theorem primeLeaf : Nat.Prime 1786949039536747 := ecPrime1786949039536747

end TailCertificate.DNew.P1493F0

public theorem TailCertificate.DNew.prime_1786949039536747 : Nat.Prime 1786949039536747 := TailCertificate.DNew.P1493F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1786949039536747


namespace TailCertificate.DNew.P1493F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime189691 : Nat.Prime 189691 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime853 : Nat.Prime 853 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime421 : Nat.Prime 421 := by norm_num

private theorem ecPrime439 : Nat.Prime 439 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime24043 : Nat.Prime 24043 := by norm_num

private theorem ecPrime10242319 : Nat.Prime 10242319 := by
  refine fastPratt 10242319 3 24 [2, 3, 71, 24043] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime24043

private theorem ecPrime15549253682023 : Nat.Prime 15549253682023 := by
  refine fastPratt 15549253682023 3 44 [2, 3, 3, 19, 23, 193, 10242319] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime23 | exact ecPrime193 | exact ecPrime10242319

private theorem ecPrime4465881340264634932699 : Nat.Prime 4465881340264634932699 := by
  refine fastPratt 4465881340264634932699 2 72 [2, 3, 7, 37, 421, 439, 15549253682023] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime37 | exact ecPrime421 | exact ecPrime439 | exact ecPrime15549253682023

private theorem ecPrime28105729466787022483035598367 : Nat.Prime 28105729466787022483035598367 := by
  refine fastPratt 28105729466787022483035598367 5 95 [2, 7, 17, 31, 853, 4465881340264634932699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime31 | exact ecPrime853 | exact ecPrime4465881340264634932699

private theorem ecPrime1279536942788231299639081365560303281 : Nat.Prime 1279536942788231299639081365560303281 := by
  refine fastPratt 1279536942788231299639081365560303281 23 120 [2, 2, 2, 2, 3, 5, 189691, 28105729466787022483035598367] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime189691 | exact ecPrime28105729466787022483035598367

public theorem primeLeaf : Nat.Prime 1279536942788231299639081365560303281 := ecPrime1279536942788231299639081365560303281

end TailCertificate.DNew.P1493F1

public theorem TailCertificate.DNew.prime_1279536942788231299639081365560303281 : Nat.Prime 1279536942788231299639081365560303281 := TailCertificate.DNew.P1493F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1279536942788231299639081365560303281


namespace TailCertificate.DNew.P1493F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime273787 : Nat.Prime 273787 := by norm_num

private theorem ecPrime1642723 : Nat.Prime 1642723 := by
  refine fastPratt 1642723 14 21 [2, 3, 273787] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime273787

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime114641 : Nat.Prime 114641 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime174929 : Nat.Prime 174929 := by norm_num

private theorem ecPrime12594889 : Nat.Prime 12594889 := by
  refine fastPratt 12594889 7 24 [2, 2, 2, 3, 3, 174929] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime174929

private theorem ecPrime654934229 : Nat.Prime 654934229 := by
  refine fastPratt 654934229 2 30 [2, 2, 13, 12594889] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime12594889

private theorem ecPrime1371731341651492890600426905825363379888291479611 : Nat.Prime 1371731341651492890600426905825363379888291479611 := by
  refine blsCheck 1371731341651492890600426905825363379888291479611 582481364230343368850807818341666317352841314697 134046709343950805370 18104422363838269963 76340807 18104422363838269962 67 [2, 3, 3, 5, 83, 239, 114641, 654934229] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime83 | exact ecPrime239 | exact ecPrime114641 | exact ecPrime654934229

private theorem ecPrime498121981049126242475323569536942024928371692676964203575169 : Nat.Prime 498121981049126242475323569536942024928371692676964203575169 := by
  refine fastPratt 498121981049126242475323569536942024928371692676964203575169 6 199 [2, 2, 2, 2, 2, 2, 2, 11, 157, 1642723, 1371731341651492890600426905825363379888291479611] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime157 | exact ecPrime1642723 | exact ecPrime1371731341651492890600426905825363379888291479611

public theorem primeLeaf : Nat.Prime 498121981049126242475323569536942024928371692676964203575169 := ecPrime498121981049126242475323569536942024928371692676964203575169

end TailCertificate.DNew.P1493F2

public theorem TailCertificate.DNew.prime_498121981049126242475323569536942024928371692676964203575169 : Nat.Prime 498121981049126242475323569536942024928371692676964203575169 := TailCertificate.DNew.P1493F2.primeLeaf

#print axioms TailCertificate.DNew.prime_498121981049126242475323569536942024928371692676964203575169

