module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1187F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime4861 : Nat.Prime 4861 := by norm_num

private theorem ecPrime13591 : Nat.Prime 13591 := by norm_num

private theorem ecPrime80800586965232340002079517833156679151 : Nat.Prime 80800586965232340002079517833156679151 := by
  refine blsCheck 80800586965232340002079517833156679151 70432976044903664929244344446493499703 30723924007550 26519732614033 85597513892 26519732614032 45 [2, 5, 5, 71, 131, 4861, 13591] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime71 | exact ecPrime131 | exact ecPrime4861 | exact ecPrime13591

public theorem primeLeaf : Nat.Prime 80800586965232340002079517833156679151 := ecPrime80800586965232340002079517833156679151

end TailCertificate.DNew.P1187F0

public theorem TailCertificate.DNew.prime_80800586965232340002079517833156679151 : Nat.Prime 80800586965232340002079517833156679151 := TailCertificate.DNew.P1187F0.primeLeaf

#print axioms TailCertificate.DNew.prime_80800586965232340002079517833156679151


namespace TailCertificate.DNew.P1187F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime3645731 : Nat.Prime 3645731 := by
  refine fastPratt 3645731 10 22 [2, 5, 11, 11, 23, 131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime23 | exact ecPrime131

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime1741 : Nat.Prime 1741 := by norm_num

private theorem ecPrime91318933 : Nat.Prime 91318933 := by
  refine fastPratt 91318933 7 27 [2, 2, 3, 3, 31, 47, 1741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime47 | exact ecPrime1741

private theorem ecPrime863 : Nat.Prime 863 := by norm_num

private theorem ecPrime1039 : Nat.Prime 1039 := by norm_num

private theorem ecPrime912481 : Nat.Prime 912481 := by norm_num

private theorem ecPrime20279169365011 : Nat.Prime 20279169365011 := by
  refine fastPratt 20279169365011 3 45 [2, 3, 5, 23, 31, 1039, 912481] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime31 | exact ecPrime1039 | exact ecPrime912481

private theorem ecPrime11153543150756051 : Nat.Prime 11153543150756051 := by
  refine fastPratt 11153543150756051 6 54 [2, 5, 5, 11, 20279169365011] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime20279169365011

private theorem ecPrime57753046434614832079 : Nat.Prime 57753046434614832079 := by
  refine fastPratt 57753046434614832079 3 66 [2, 3, 863, 11153543150756051] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime863 | exact ecPrime11153543150756051

private theorem ecPrime171626481349751486317639802782668136380178345486149506479457624957333 : Nat.Prime 171626481349751486317639802782668136380178345486149506479457624957333 := by
  refine partialOrder 171626481349751486317639802782668136380178345486149506479457624957333 82965809636000876245801064883289293641844336404364198331483549375187 1768919928891087429623367021659579164 121 [2, 2, 23, 3645731, 91318933, 57753046434614832079] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime3645731 | exact ecPrime91318933 | exact ecPrime57753046434614832079

public theorem primeLeaf : Nat.Prime 171626481349751486317639802782668136380178345486149506479457624957333 := ecPrime171626481349751486317639802782668136380178345486149506479457624957333

end TailCertificate.DNew.P1187F1

public theorem TailCertificate.DNew.prime_171626481349751486317639802782668136380178345486149506479457624957333 : Nat.Prime 171626481349751486317639802782668136380178345486149506479457624957333 := TailCertificate.DNew.P1187F1.primeLeaf

#print axioms TailCertificate.DNew.prime_171626481349751486317639802782668136380178345486149506479457624957333

