module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0407F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime8369 : Nat.Prime 8369 := by norm_num

public theorem primeLeaf : Nat.Prime 8369 := ecPrime8369

end TailCertificate.DNew.P0407F0

public theorem TailCertificate.DNew.prime_8369 : Nat.Prime 8369 := TailCertificate.DNew.P0407F0.primeLeaf

#print axioms TailCertificate.DNew.prime_8369


namespace TailCertificate.DNew.P0407F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime12799 : Nat.Prime 12799 := by norm_num

private theorem ecPrime16101143 : Nat.Prime 16101143 := by
  refine fastPratt 16101143 5 24 [2, 17, 37, 12799] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime37 | exact ecPrime12799

public theorem primeLeaf : Nat.Prime 16101143 := ecPrime16101143

end TailCertificate.DNew.P0407F1

public theorem TailCertificate.DNew.prime_16101143 : Nat.Prime 16101143 := TailCertificate.DNew.P0407F1.primeLeaf

#print axioms TailCertificate.DNew.prime_16101143


namespace TailCertificate.DNew.P0407F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime6907 : Nat.Prime 6907 := by norm_num

private theorem ecPrime56857 : Nat.Prime 56857 := by norm_num

private theorem ecPrime1822965849959 : Nat.Prime 1822965849959 := by
  refine fastPratt 1822965849959 7 41 [2, 11, 211, 6907, 56857] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime211 | exact ecPrime6907 | exact ecPrime56857

public theorem primeLeaf : Nat.Prime 1822965849959 := ecPrime1822965849959

end TailCertificate.DNew.P0407F2

public theorem TailCertificate.DNew.prime_1822965849959 : Nat.Prime 1822965849959 := TailCertificate.DNew.P0407F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1822965849959


namespace TailCertificate.DNew.P0407F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime21803 : Nat.Prime 21803 := by norm_num

private theorem ecPrime2813895181 : Nat.Prime 2813895181 := by
  refine fastPratt 2813895181 2 32 [2, 2, 3, 3, 3, 5, 239, 21803] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime239 | exact ecPrime21803

private theorem ecPrime17282944201703 : Nat.Prime 17282944201703 := by
  refine fastPratt 17282944201703 5 44 [2, 37, 83, 2813895181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime83 | exact ecPrime2813895181

public theorem primeLeaf : Nat.Prime 17282944201703 := ecPrime17282944201703

end TailCertificate.DNew.P0407F3

public theorem TailCertificate.DNew.prime_17282944201703 : Nat.Prime 17282944201703 := TailCertificate.DNew.P0407F3.primeLeaf

#print axioms TailCertificate.DNew.prime_17282944201703


namespace TailCertificate.DNew.P0407F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime596599 : Nat.Prime 596599 := by norm_num

private theorem ecPrime1822759559392352685786257 : Nat.Prime 1822759559392352685786257 := by
  refine blsCheck 1822759559392352685786257 171882622945172193994877 295913104 246521681 20816177 246521680 29 [2, 2, 2, 2, 31, 596599] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime596599

public theorem primeLeaf : Nat.Prime 1822759559392352685786257 := ecPrime1822759559392352685786257

end TailCertificate.DNew.P0407F4

public theorem TailCertificate.DNew.prime_1822759559392352685786257 : Nat.Prime 1822759559392352685786257 := TailCertificate.DNew.P0407F4.primeLeaf

#print axioms TailCertificate.DNew.prime_1822759559392352685786257


namespace TailCertificate.DNew.P0407F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19121 : Nat.Prime 19121 := by norm_num

private theorem ecPrime27653 : Nat.Prime 27653 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime30689 : Nat.Prime 30689 := by norm_num

private theorem ecPrime468191 : Nat.Prime 468191 := by norm_num

private theorem ecPrime3745529 : Nat.Prime 3745529 := by
  refine fastPratt 3745529 3 22 [2, 2, 2, 468191] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime468191

private theorem ecPrime42530219607971 : Nat.Prime 42530219607971 := by
  refine fastPratt 42530219607971 2 46 [2, 5, 37, 30689, 3745529] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37 | exact ecPrime30689 | exact ecPrime3745529

private theorem ecPrime6017397054781131115963998269230912496323046097871 : Nat.Prime 6017397054781131115963998269230912496323046097871 := by
  refine blsCheck 6017397054781131115963998269230912496323046097871 6002083969288574162872320217218371947203204122123 2023918358513971055996070 949223828505522388647671 1 949223828505522388647670 81 [2, 3, 3, 5, 19121, 27653, 42530219607971] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19121 | exact ecPrime27653 | exact ecPrime42530219607971

public theorem primeLeaf : Nat.Prime 6017397054781131115963998269230912496323046097871 := ecPrime6017397054781131115963998269230912496323046097871

end TailCertificate.DNew.P0407F5

public theorem TailCertificate.DNew.prime_6017397054781131115963998269230912496323046097871 : Nat.Prime 6017397054781131115963998269230912496323046097871 := TailCertificate.DNew.P0407F5.primeLeaf

#print axioms TailCertificate.DNew.prime_6017397054781131115963998269230912496323046097871

