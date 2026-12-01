module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1723F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime1249 : Nat.Prime 1249 := by norm_num

private theorem ecPrime5651 : Nat.Prime 5651 := by norm_num

private theorem ecPrime14116199 : Nat.Prime 14116199 := by
  refine fastPratt 14116199 11 24 [2, 1249, 5651] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1249 | exact ecPrime5651

private theorem ecPrime11068059917533 : Nat.Prime 11068059917533 := by
  refine fastPratt 11068059917533 5 44 [2, 2, 3, 223, 293, 14116199] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime223 | exact ecPrime293 | exact ecPrime14116199

private theorem ecPrime243497318185727 : Nat.Prime 243497318185727 := by
  refine fastPratt 243497318185727 5 48 [2, 11, 11068059917533] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime11068059917533

public theorem primeLeaf : Nat.Prime 243497318185727 := ecPrime243497318185727

end TailCertificate.DNew.P1723F0

public theorem TailCertificate.DNew.prime_243497318185727 : Nat.Prime 243497318185727 := TailCertificate.DNew.P1723F0.primeLeaf

#print axioms TailCertificate.DNew.prime_243497318185727


namespace TailCertificate.DNew.P1723F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime2447 : Nat.Prime 2447 := by norm_num

private theorem ecPrime134683 : Nat.Prime 134683 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime6599 : Nat.Prime 6599 := by norm_num

private theorem ecPrime25234577 : Nat.Prime 25234577 := by
  refine fastPratt 25234577 3 25 [2, 2, 2, 2, 239, 6599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime239 | exact ecPrime6599

private theorem ecPrime1084312602597876731721658939830938041763178331 : Nat.Prime 1084312602597876731721658939830938041763178331 := by
  refine blsCheck 1084312602597876731721658939830938041763178331 82039611411912362231399239656176731406523757 249496257087620310 60693661716589343 17419129020 60693661716589342 58 [2, 3, 5, 2447, 134683, 25234577] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime2447 | exact ecPrime134683 | exact ecPrime25234577

public theorem primeLeaf : Nat.Prime 1084312602597876731721658939830938041763178331 := ecPrime1084312602597876731721658939830938041763178331

end TailCertificate.DNew.P1723F1

public theorem TailCertificate.DNew.prime_1084312602597876731721658939830938041763178331 : Nat.Prime 1084312602597876731721658939830938041763178331 := TailCertificate.DNew.P1723F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1084312602597876731721658939830938041763178331


namespace TailCertificate.DNew.P1723F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime809 : Nat.Prime 809 := by norm_num

private theorem ecPrime23581 : Nat.Prime 23581 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime26513 : Nat.Prime 26513 := by norm_num

private theorem ecPrime87651979 : Nat.Prime 87651979 := by
  refine fastPratt 87651979 3 27 [2, 3, 19, 29, 26513] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime29 | exact ecPrime26513

private theorem ecPrime1113180133301 : Nat.Prime 1113180133301 := by
  refine fastPratt 1113180133301 2 41 [2, 2, 5, 5, 127, 87651979] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime127 | exact ecPrime87651979

private theorem ecPrime2510663798820529327997937293209140430785216327408540271 : Nat.Prime 2510663798820529327997937293209140430785216327408540271 := by
  refine blsCheck 2510663798820529327997937293209140430785216327408540271 1429038904676552432978592487952124018380662455152648610 57974743240615226650170 15589342725022500529531 746983300 15589342725022500529530 76 [2, 3, 5, 7, 13, 809, 23581, 1113180133301] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime13 | exact ecPrime809 | exact ecPrime23581 | exact ecPrime1113180133301

public theorem primeLeaf : Nat.Prime 2510663798820529327997937293209140430785216327408540271 := ecPrime2510663798820529327997937293209140430785216327408540271

end TailCertificate.DNew.P1723F2

public theorem TailCertificate.DNew.prime_2510663798820529327997937293209140430785216327408540271 : Nat.Prime 2510663798820529327997937293209140430785216327408540271 := TailCertificate.DNew.P1723F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2510663798820529327997937293209140430785216327408540271

