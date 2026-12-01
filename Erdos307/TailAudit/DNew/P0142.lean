module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0142F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime6823 : Nat.Prime 6823 := by norm_num

private theorem ecPrime16948333 : Nat.Prime 16948333 := by
  refine fastPratt 16948333 6 25 [2, 2, 3, 3, 3, 23, 6823] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime6823

public theorem primeLeaf : Nat.Prime 16948333 := ecPrime16948333

end TailCertificate.DNew.P0142F0

public theorem TailCertificate.DNew.prime_16948333 : Nat.Prime 16948333 := TailCertificate.DNew.P0142F0.primeLeaf

#print axioms TailCertificate.DNew.prime_16948333


namespace TailCertificate.DNew.P0142F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime564133 : Nat.Prime 564133 := by norm_num

private theorem ecPrime19180523 : Nat.Prime 19180523 := by
  refine fastPratt 19180523 2 25 [2, 17, 564133] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime564133

public theorem primeLeaf : Nat.Prime 19180523 := ecPrime19180523

end TailCertificate.DNew.P0142F1

public theorem TailCertificate.DNew.prime_19180523 : Nat.Prime 19180523 := TailCertificate.DNew.P0142F1.primeLeaf

#print axioms TailCertificate.DNew.prime_19180523


namespace TailCertificate.DNew.P0142F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1453 : Nat.Prime 1453 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime108179 : Nat.Prime 108179 := by norm_num

private theorem ecPrime3461729 : Nat.Prime 3461729 := by
  refine fastPratt 3461729 3 22 [2, 2, 2, 2, 2, 108179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime108179

private theorem ecPrime152316077 : Nat.Prime 152316077 := by
  refine fastPratt 152316077 3 28 [2, 2, 11, 3461729] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime3461729

private theorem ecPrime442630519763 : Nat.Prime 442630519763 := by
  refine fastPratt 442630519763 2 39 [2, 1453, 152316077] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1453 | exact ecPrime152316077

public theorem primeLeaf : Nat.Prime 442630519763 := ecPrime442630519763

end TailCertificate.DNew.P0142F2

public theorem TailCertificate.DNew.prime_442630519763 : Nat.Prime 442630519763 := TailCertificate.DNew.P0142F2.primeLeaf

#print axioms TailCertificate.DNew.prime_442630519763


namespace TailCertificate.DNew.P0142F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime4091627 : Nat.Prime 4091627 := by
  refine fastPratt 4091627 6 22 [2, 7, 11, 163, 163] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime163

private theorem ecPrime7006829404961 : Nat.Prime 7006829404961 := by
  refine fastPratt 7006829404961 6 43 [2, 2, 2, 2, 2, 5, 7, 11, 139, 4091627] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime139 | exact ecPrime4091627

public theorem primeLeaf : Nat.Prime 7006829404961 := ecPrime7006829404961

end TailCertificate.DNew.P0142F3

public theorem TailCertificate.DNew.prime_7006829404961 : Nat.Prime 7006829404961 := TailCertificate.DNew.P0142F3.primeLeaf

#print axioms TailCertificate.DNew.prime_7006829404961


namespace TailCertificate.DNew.P0142F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime21563 : Nat.Prime 21563 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1151 : Nat.Prime 1151 := by norm_num

private theorem ecPrime2334229 : Nat.Prime 2334229 := by
  refine fastPratt 2334229 2 22 [2, 2, 3, 13, 13, 1151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime1151

private theorem ecPrime68399833967869071762447983723 : Nat.Prime 68399833967869071762447983723 := by
  refine blsCheck 68399833967869071762447983723 60339755173786289139878288124 1912653237226 876115578375 18697 876115578374 41 [2, 19, 21563, 2334229] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime21563 | exact ecPrime2334229

private theorem ecPrime1466492440271112898586884771021121 : Nat.Prime 1466492440271112898586884771021121 := by
  refine fastPratt 1466492440271112898586884771021121 3 111 [2, 2, 2, 2, 2, 2, 5, 67, 68399833967869071762447983723] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime67 | exact ecPrime68399833967869071762447983723

public theorem primeLeaf : Nat.Prime 1466492440271112898586884771021121 := ecPrime1466492440271112898586884771021121

end TailCertificate.DNew.P0142F4

public theorem TailCertificate.DNew.prime_1466492440271112898586884771021121 : Nat.Prime 1466492440271112898586884771021121 := TailCertificate.DNew.P0142F4.primeLeaf

#print axioms TailCertificate.DNew.prime_1466492440271112898586884771021121


namespace TailCertificate.DNew.P0142F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime226991 : Nat.Prime 226991 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime1499 : Nat.Prime 1499 := by norm_num

private theorem ecPrime19448027 : Nat.Prime 19448027 := by
  refine fastPratt 19448027 2 25 [2, 13, 499, 1499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime499 | exact ecPrime1499

private theorem ecPrime182755435363075655488223260674310439 : Nat.Prime 182755435363075655488223260674310439 := by
  refine blsCheck 182755435363075655488223260674310439 129585656119192726651748923366228539 1915904759992538 1430179904430145 49787 1430179904430144 51 [2, 7, 31, 226991, 19448027] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime31 | exact ecPrime226991 | exact ecPrime19448027

public theorem primeLeaf : Nat.Prime 182755435363075655488223260674310439 := ecPrime182755435363075655488223260674310439

end TailCertificate.DNew.P0142F5

public theorem TailCertificate.DNew.prime_182755435363075655488223260674310439 : Nat.Prime 182755435363075655488223260674310439 := TailCertificate.DNew.P0142F5.primeLeaf

#print axioms TailCertificate.DNew.prime_182755435363075655488223260674310439

