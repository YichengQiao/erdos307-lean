module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3357F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime48383 : Nat.Prime 48383 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime1153 : Nat.Prime 1153 := by norm_num

private theorem ecPrime69341 : Nat.Prime 69341 := by norm_num

private theorem ecPrime14038472623517057 : Nat.Prime 14038472623517057 := by
  refine fastPratt 14038472623517057 3 54 [2, 2, 2, 2, 2, 2, 2, 11, 13, 53, 181, 1153, 69341] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime53 | exact ecPrime181 | exact ecPrime1153 | exact ecPrime69341

private theorem ecPrime80148363671347840722059 : Nat.Prime 80148363671347840722059 := by
  refine fastPratt 80148363671347840722059 2 77 [2, 59, 48383, 14038472623517057] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime48383 | exact ecPrime14038472623517057

public theorem primeLeaf : Nat.Prime 80148363671347840722059 := ecPrime80148363671347840722059

end TailCertificate.DNew.P3357F0

public theorem TailCertificate.DNew.prime_80148363671347840722059 : Nat.Prime 80148363671347840722059 := TailCertificate.DNew.P3357F0.primeLeaf

#print axioms TailCertificate.DNew.prime_80148363671347840722059


namespace TailCertificate.DNew.P3357F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime17207 : Nat.Prime 17207 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime9497 : Nat.Prime 9497 := by norm_num

private theorem ecPrime80819471 : Nat.Prime 80819471 := by
  refine fastPratt 80819471 13 27 [2, 5, 23, 37, 9497] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime37 | exact ecPrime9497

private theorem ecPrime161638943 : Nat.Prime 161638943 := by
  refine fastPratt 161638943 5 28 [2, 80819471] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime80819471

private theorem ecPrime323277887 : Nat.Prime 323277887 := by
  refine fastPratt 323277887 5 29 [2, 161638943] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime161638943

private theorem ecPrime270108797480934612180247 : Nat.Prime 270108797480934612180247 := by
  refine blsCheck 270108797480934612180247 150646539700051957786966 40733013762 32452669639 162 32452669638 36 [2, 3, 3, 7, 323277887] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime323277887

private theorem ecPrime17286963038779815179535809 : Nat.Prime 17286963038779815179535809 := by
  refine fastPratt 17286963038779815179535809 3 84 [2, 2, 2, 2, 2, 2, 270108797480934612180247] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime270108797480934612180247

private theorem ecPrime10113530282281665513005270625743 : Nat.Prime 10113530282281665513005270625743 := by
  refine fastPratt 10113530282281665513005270625743 5 103 [2, 17, 17207, 17286963038779815179535809] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime17207 | exact ecPrime17286963038779815179535809

public theorem primeLeaf : Nat.Prime 10113530282281665513005270625743 := ecPrime10113530282281665513005270625743

end TailCertificate.DNew.P3357F1

public theorem TailCertificate.DNew.prime_10113530282281665513005270625743 : Nat.Prime 10113530282281665513005270625743 := TailCertificate.DNew.P3357F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10113530282281665513005270625743


namespace TailCertificate.DNew.P3357F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime6359 : Nat.Prime 6359 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime977 : Nat.Prime 977 := by norm_num

private theorem ecPrime5297 : Nat.Prime 5297 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime1956979 : Nat.Prime 1956979 := by
  refine fastPratt 1956979 2 21 [2, 3, 3, 23, 29, 163] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime29 | exact ecPrime163

private theorem ecPrime7827917 : Nat.Prime 7827917 := by
  refine fastPratt 7827917 2 23 [2, 2, 1956979] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1956979

private theorem ecPrime8446322443001 : Nat.Prime 8446322443001 := by
  refine fastPratt 8446322443001 3 43 [2, 2, 2, 5, 5, 5, 13, 83, 7827917] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime83 | exact ecPrime7827917

private theorem ecPrime35778621868552237 : Nat.Prime 35778621868552237 := by
  refine fastPratt 35778621868552237 5 55 [2, 2, 3, 353, 8446322443001] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime353 | exact ecPrime8446322443001

private theorem ecPrime38281875458608042449765757779015734909 : Nat.Prime 38281875458608042449765757779015734909 := by
  refine blsCheck 38281875458608042449765757779015734909 30373042968382425887108680700028806361 3291633211906805804 1755155414195604665 3 1755155414195604664 62 [2, 2, 23, 35778621868552237] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime35778621868552237

private theorem ecPrime1879484590697985180681681797814232004136464446192189 : Nat.Prime 1879484590697985180681681797814232004136464446192189 := by
  refine fastPratt 1879484590697985180681681797814232004136464446192189 6 171 [2, 2, 3, 3, 3, 13, 29, 233, 977, 5297, 38281875458608042449765757779015734909] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime29 | exact ecPrime233 | exact ecPrime977 | exact ecPrime5297 | exact ecPrime38281875458608042449765757779015734909

private theorem ecPrime23903285024496975527909629104601402628607554826672259703 : Nat.Prime 23903285024496975527909629104601402628607554826672259703 := by
  refine fastPratt 23903285024496975527909629104601402628607554826672259703 5 184 [2, 6359, 1879484590697985180681681797814232004136464446192189] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime6359 | exact ecPrime1879484590697985180681681797814232004136464446192189

public theorem primeLeaf : Nat.Prime 23903285024496975527909629104601402628607554826672259703 := ecPrime23903285024496975527909629104601402628607554826672259703

end TailCertificate.DNew.P3357F2

public theorem TailCertificate.DNew.prime_23903285024496975527909629104601402628607554826672259703 : Nat.Prime 23903285024496975527909629104601402628607554826672259703 := TailCertificate.DNew.P3357F2.primeLeaf

#print axioms TailCertificate.DNew.prime_23903285024496975527909629104601402628607554826672259703

