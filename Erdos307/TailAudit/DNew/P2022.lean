module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2022F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime449 : Nat.Prime 449 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime1877 : Nat.Prime 1877 := by norm_num

private theorem ecPrime16267 : Nat.Prime 16267 := by norm_num

private theorem ecPrime40153 : Nat.Prime 40153 := by norm_num

private theorem ecPrime7998410517025349 : Nat.Prime 7998410517025349 := by
  refine fastPratt 7998410517025349 2 53 [2, 2, 7, 233, 1877, 16267, 40153] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime233 | exact ecPrime1877 | exact ecPrime16267 | exact ecPrime40153

private theorem ecPrime318368732219676991597 : Nat.Prime 318368732219676991597 := by
  refine fastPratt 318368732219676991597 2 69 [2, 2, 3, 31, 107, 7998410517025349] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime107 | exact ecPrime7998410517025349

private theorem ecPrime86054431581514251474685907 : Nat.Prime 86054431581514251474685907 := by
  refine fastPratt 86054431581514251474685907 2 87 [2, 7, 43, 449, 318368732219676991597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime43 | exact ecPrime449 | exact ecPrime318368732219676991597

public theorem primeLeaf : Nat.Prime 86054431581514251474685907 := ecPrime86054431581514251474685907

end TailCertificate.DNew.P2022F0

public theorem TailCertificate.DNew.prime_86054431581514251474685907 : Nat.Prime 86054431581514251474685907 := TailCertificate.DNew.P2022F0.primeLeaf

#print axioms TailCertificate.DNew.prime_86054431581514251474685907


namespace TailCertificate.DNew.P2022F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime13619 : Nat.Prime 13619 := by norm_num

private theorem ecPrime24677629 : Nat.Prime 24677629 := by
  refine fastPratt 24677629 2 25 [2, 2, 3, 151, 13619] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime151 | exact ecPrime13619

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime3259 : Nat.Prime 3259 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime4943 : Nat.Prime 4943 := by norm_num

private theorem ecPrime6554419 : Nat.Prime 6554419 := by
  refine fastPratt 6554419 3 23 [2, 3, 13, 17, 4943] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime17 | exact ecPrime4943

private theorem ecPrime2819632400773 : Nat.Prime 2819632400773 := by
  refine fastPratt 2819632400773 13 42 [2, 2, 3, 11, 3259, 6554419] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime3259 | exact ecPrime6554419

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime379 : Nat.Prime 379 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime683 : Nat.Prime 683 := by norm_num

private theorem ecPrime1331851 : Nat.Prime 1331851 := by
  refine fastPratt 1331851 2 21 [2, 3, 5, 5, 13, 683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime683

private theorem ecPrime23973319 : Nat.Prime 23973319 := by
  refine fastPratt 23973319 3 25 [2, 3, 3, 1331851] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1331851

private theorem ecPrime2767670485299413 : Nat.Prime 2767670485299413 := by
  refine fastPratt 2767670485299413 2 52 [2, 2, 7, 11, 23, 43, 379, 23973319] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime23 | exact ecPrime43 | exact ecPrime379 | exact ecPrime23973319

private theorem ecPrime7452639902470449300751374483122508133927869594489669054006484966929602058387349081340099 : Nat.Prime 7452639902470449300751374483122508133927869594489669054006484966929602058387349081340099 := by
  refine blsCheck 7452639902470449300751374483122508133927869594489669054006484966929602058387349081340099 1623206288595258654747301359772455559149272333741743818954520004040250766929914663192212 385159222507635031659023707372127242 51032314326011069908019232723775377 50237675311190326 51032314326011069908019232723775376 119 [2, 24677629, 2819632400773, 2767670485299413] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime24677629 | exact ecPrime2819632400773 | exact ecPrime2767670485299413

public theorem primeLeaf : Nat.Prime 7452639902470449300751374483122508133927869594489669054006484966929602058387349081340099 := ecPrime7452639902470449300751374483122508133927869594489669054006484966929602058387349081340099

end TailCertificate.DNew.P2022F1

public theorem TailCertificate.DNew.prime_7452639902470449300751374483122508133927869594489669054006484966929602058387349081340099 : Nat.Prime 7452639902470449300751374483122508133927869594489669054006484966929602058387349081340099 := TailCertificate.DNew.P2022F1.primeLeaf

#print axioms TailCertificate.DNew.prime_7452639902470449300751374483122508133927869594489669054006484966929602058387349081340099

