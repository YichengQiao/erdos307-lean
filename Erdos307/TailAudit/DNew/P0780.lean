module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0780F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime214133 : Nat.Prime 214133 := by norm_num

private theorem ecPrime59100709 : Nat.Prime 59100709 := by
  refine fastPratt 59100709 2 26 [2, 2, 3, 23, 214133] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime214133

public theorem primeLeaf : Nat.Prime 59100709 := ecPrime59100709

end TailCertificate.DNew.P0780F0

public theorem TailCertificate.DNew.prime_59100709 : Nat.Prime 59100709 := TailCertificate.DNew.P0780F0.primeLeaf

#print axioms TailCertificate.DNew.prime_59100709


namespace TailCertificate.DNew.P0780F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime601 : Nat.Prime 601 := by norm_num

private theorem ecPrime38287 : Nat.Prime 38287 := by norm_num

private theorem ecPrime77081 : Nat.Prime 77081 := by norm_num

private theorem ecPrime447156736314276277 : Nat.Prime 447156736314276277 := by
  refine fastPratt 447156736314276277 2 59 [2, 2, 3, 3, 47, 149, 601, 38287, 77081] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime47 | exact ecPrime149 | exact ecPrime601 | exact ecPrime38287 | exact ecPrime77081

public theorem primeLeaf : Nat.Prime 447156736314276277 := ecPrime447156736314276277

end TailCertificate.DNew.P0780F1

public theorem TailCertificate.DNew.prime_447156736314276277 : Nat.Prime 447156736314276277 := TailCertificate.DNew.P0780F1.primeLeaf

#print axioms TailCertificate.DNew.prime_447156736314276277


namespace TailCertificate.DNew.P0780F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime431 : Nat.Prime 431 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime3793 : Nat.Prime 3793 := by norm_num

private theorem ecPrime2503381 : Nat.Prime 2503381 := by
  refine fastPratt 2503381 6 22 [2, 2, 3, 5, 11, 3793] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime3793

private theorem ecPrime552857674916401 : Nat.Prime 552857674916401 := by
  refine fastPratt 552857674916401 11 49 [2, 2, 2, 2, 3, 5, 5, 7, 61, 431, 2503381] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime61 | exact ecPrime431 | exact ecPrime2503381

private theorem ecPrime15280795448225589523049471954248370921 : Nat.Prime 15280795448225589523049471954248370921 := by
  refine blsCheck 15280795448225589523049471954248370921 6267853370733982624370741049350225358 287485990956528520 255760528259560941 184 255760528259560940 58 [2, 2, 2, 5, 13, 552857674916401] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime552857674916401

public theorem primeLeaf : Nat.Prime 15280795448225589523049471954248370921 := ecPrime15280795448225589523049471954248370921

end TailCertificate.DNew.P0780F2

public theorem TailCertificate.DNew.prime_15280795448225589523049471954248370921 : Nat.Prime 15280795448225589523049471954248370921 := TailCertificate.DNew.P0780F2.primeLeaf

#print axioms TailCertificate.DNew.prime_15280795448225589523049471954248370921


namespace TailCertificate.DNew.P0780F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime12037 : Nat.Prime 12037 := by norm_num

private theorem ecPrime5609243 : Nat.Prime 5609243 := by
  refine fastPratt 5609243 2 23 [2, 233, 12037] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime233 | exact ecPrime12037

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime1637 : Nat.Prime 1637 := by norm_num

private theorem ecPrime1424191 : Nat.Prime 1424191 := by
  refine fastPratt 1424191 3 21 [2, 3, 5, 29, 1637] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime29 | exact ecPrime1637

private theorem ecPrime128177191 : Nat.Prime 128177191 := by
  refine fastPratt 128177191 7 27 [2, 3, 3, 5, 1424191] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1424191

private theorem ecPrime6774420898733 : Nat.Prime 6774420898733 := by
  refine fastPratt 6774420898733 2 43 [2, 2, 73, 181, 128177191] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime73 | exact ecPrime181 | exact ecPrime128177191

private theorem ecPrime1468438159487361666775316136704081283118138700514173 : Nat.Prime 1468438159487361666775316136704081283118138700514173 := by
  refine blsCheck 1468438159487361666775316136704081283118138700514173 316570973577071700637609318706595467410148849999500 16263731646256325742932 14098229575189870965787 5551562 14098229575189870965786 74 [2, 2, 107, 5609243, 6774420898733] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime107 | exact ecPrime5609243 | exact ecPrime6774420898733

public theorem primeLeaf : Nat.Prime 1468438159487361666775316136704081283118138700514173 := ecPrime1468438159487361666775316136704081283118138700514173

end TailCertificate.DNew.P0780F3

public theorem TailCertificate.DNew.prime_1468438159487361666775316136704081283118138700514173 : Nat.Prime 1468438159487361666775316136704081283118138700514173 := TailCertificate.DNew.P0780F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1468438159487361666775316136704081283118138700514173

