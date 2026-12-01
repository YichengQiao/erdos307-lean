module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0959F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime517823 : Nat.Prime 517823 := by norm_num

private theorem ecPrime153275609 : Nat.Prime 153275609 := by
  refine fastPratt 153275609 3 28 [2, 2, 2, 37, 517823] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime517823

public theorem primeLeaf : Nat.Prime 153275609 := ecPrime153275609

end TailCertificate.DNew.P0959F0

public theorem TailCertificate.DNew.prime_153275609 : Nat.Prime 153275609 := TailCertificate.DNew.P0959F0.primeLeaf

#print axioms TailCertificate.DNew.prime_153275609


namespace TailCertificate.DNew.P0959F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime18973 : Nat.Prime 18973 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime26561 : Nat.Prime 26561 := by norm_num

private theorem ecPrime229540163 : Nat.Prime 229540163 := by
  refine fastPratt 229540163 2 28 [2, 29, 149, 26561] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime149 | exact ecPrime26561

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime51679 : Nat.Prime 51679 := by norm_num

private theorem ecPrime9040104113 : Nat.Prime 9040104113 := by
  refine fastPratt 9040104113 3 34 [2, 2, 2, 2, 13, 29, 29, 51679] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime29 | exact ecPrime51679

private theorem ecPrime8300267886539961677 : Nat.Prime 8300267886539961677 := by
  refine fastPratt 8300267886539961677 2 63 [2, 2, 229540163, 9040104113] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime229540163 | exact ecPrime9040104113

private theorem ecPrime856066621475150158592011357 : Nat.Prime 856066621475150158592011357 := by
  refine fastPratt 856066621475150158592011357 2 90 [2, 2, 3, 3, 151, 18973, 8300267886539961677] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime151 | exact ecPrime18973 | exact ecPrime8300267886539961677

public theorem primeLeaf : Nat.Prime 856066621475150158592011357 := ecPrime856066621475150158592011357

end TailCertificate.DNew.P0959F1

public theorem TailCertificate.DNew.prime_856066621475150158592011357 : Nat.Prime 856066621475150158592011357 := TailCertificate.DNew.P0959F1.primeLeaf

#print axioms TailCertificate.DNew.prime_856066621475150158592011357


namespace TailCertificate.DNew.P0959F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime5273 : Nat.Prime 5273 := by norm_num

private theorem ecPrime12983 : Nat.Prime 12983 := by norm_num

private theorem ecPrime31699 : Nat.Prime 31699 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime1987 : Nat.Prime 1987 := by norm_num

private theorem ecPrime112579447 : Nat.Prime 112579447 := by
  refine fastPratt 112579447 6 27 [2, 3, 7, 19, 71, 1987] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime71 | exact ecPrime1987

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime331543 : Nat.Prime 331543 := by norm_num

private theorem ecPrime12937470947 : Nat.Prime 12937470947 := by
  refine fastPratt 12937470947 2 34 [2, 109, 179, 331543] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime109 | exact ecPrime179 | exact ecPrime331543

private theorem ecPrime62484498088637966608800605642158070191230283644145114109136244114384048799 : Nat.Prime 62484498088637966608800605642158070191230283644145114109136244114384048799 := by
  refine blsCheck 62484498088637966608800605642158070191230283644145114109136244114384048799 27155063514297953996800662329896189354602602178052465459147027384943400774 638466710676265201447941974427338 209452100463740251324413882328245 153283627 209452100463740251324413882328244 109 [2, 101, 5273, 12983, 31699, 112579447, 12937470947] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime101 | exact ecPrime5273 | exact ecPrime12983 | exact ecPrime31699 | exact ecPrime112579447 | exact ecPrime12937470947

private theorem ecPrime749813977063655599305607267705896842294763403729741369309634929372608585589 : Nat.Prime 749813977063655599305607267705896842294763403729741369309634929372608585589 := by
  refine fastPratt 749813977063655599305607267705896842294763403729741369309634929372608585589 2 249 [2, 2, 3, 62484498088637966608800605642158070191230283644145114109136244114384048799] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime62484498088637966608800605642158070191230283644145114109136244114384048799

public theorem primeLeaf : Nat.Prime 749813977063655599305607267705896842294763403729741369309634929372608585589 := ecPrime749813977063655599305607267705896842294763403729741369309634929372608585589

end TailCertificate.DNew.P0959F2

public theorem TailCertificate.DNew.prime_749813977063655599305607267705896842294763403729741369309634929372608585589 : Nat.Prime 749813977063655599305607267705896842294763403729741369309634929372608585589 := TailCertificate.DNew.P0959F2.primeLeaf

#print axioms TailCertificate.DNew.prime_749813977063655599305607267705896842294763403729741369309634929372608585589

