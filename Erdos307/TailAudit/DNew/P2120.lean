module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2120F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime127979 : Nat.Prime 127979 := by norm_num

public theorem primeLeaf : Nat.Prime 127979 := ecPrime127979

end TailCertificate.DNew.P2120F0

public theorem TailCertificate.DNew.prime_127979 : Nat.Prime 127979 := TailCertificate.DNew.P2120F0.primeLeaf

#print axioms TailCertificate.DNew.prime_127979


namespace TailCertificate.DNew.P2120F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime389 : Nat.Prime 389 := by norm_num

private theorem ecPrime628013 : Nat.Prime 628013 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime1049 : Nat.Prime 1049 := by norm_num

private theorem ecPrime37847921 : Nat.Prime 37847921 := by
  refine fastPratt 37847921 6 26 [2, 2, 2, 2, 5, 11, 41, 1049] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime41 | exact ecPrime1049

private theorem ecPrime12389821856583785981 : Nat.Prime 12389821856583785981 := by
  refine fastPratt 12389821856583785981 2 64 [2, 2, 5, 67, 389, 628013, 37847921] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime67 | exact ecPrime389 | exact ecPrime628013 | exact ecPrime37847921

private theorem ecPrime169121068342368678640651 : Nat.Prime 169121068342368678640651 := by
  refine fastPratt 169121068342368678640651 2 78 [2, 3, 5, 5, 7, 13, 12389821856583785981] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime13 | exact ecPrime12389821856583785981

public theorem primeLeaf : Nat.Prime 169121068342368678640651 := ecPrime169121068342368678640651

end TailCertificate.DNew.P2120F1

public theorem TailCertificate.DNew.prime_169121068342368678640651 : Nat.Prime 169121068342368678640651 := TailCertificate.DNew.P2120F1.primeLeaf

#print axioms TailCertificate.DNew.prime_169121068342368678640651


namespace TailCertificate.DNew.P2120F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime12583 : Nat.Prime 12583 := by norm_num

private theorem ecPrime24197 : Nat.Prime 24197 := by norm_num

private theorem ecPrime72525931830950934599102303 : Nat.Prime 72525931830950934599102303 := by
  refine blsCheck 72525931830950934599102303 30564944912392276639464779 608941702 25846091 195587855 25846075 30 [2, 12583, 24197] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime12583 | exact ecPrime24197

public theorem primeLeaf : Nat.Prime 72525931830950934599102303 := ecPrime72525931830950934599102303

end TailCertificate.DNew.P2120F2

public theorem TailCertificate.DNew.prime_72525931830950934599102303 : Nat.Prime 72525931830950934599102303 := TailCertificate.DNew.P2120F2.primeLeaf

#print axioms TailCertificate.DNew.prime_72525931830950934599102303


namespace TailCertificate.DNew.P2120F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime5119 : Nat.Prime 5119 := by norm_num

private theorem ecPrime292243711 : Nat.Prime 292243711 := by
  refine fastPratt 292243711 6 29 [2, 3, 5, 11, 173, 5119] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime173 | exact ecPrime5119

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime20023 : Nat.Prime 20023 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime2837 : Nat.Prime 2837 := by norm_num

private theorem ecPrime474757 : Nat.Prime 474757 := by norm_num

private theorem ecPrime40406568271 : Nat.Prime 40406568271 := by
  refine fastPratt 40406568271 11 36 [2, 3, 5, 2837, 474757] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime2837 | exact ecPrime474757

private theorem ecPrime193479930488668681208064936130739 : Nat.Prime 193479930488668681208064936130739 := by
  refine blsCheck 193479930488668681208064936130739 81680320134508679179804336847990 4767975055978 3529361962965 8510752 3529361962964 43 [2, 59, 40406568271] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime40406568271

private theorem ecPrime8739853750281926936638413991624895465233 : Nat.Prime 8739853750281926936638413991624895465233 := by
  refine fastPratt 8739853750281926936638413991624895465233 5 133 [2, 2, 2, 2, 3, 47, 20023, 193479930488668681208064936130739] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime47 | exact ecPrime20023 | exact ecPrime193479930488668681208064936130739

private theorem ecPrime47584136679389021538735560802344155567012202135721691 : Nat.Prime 47584136679389021538735560802344155567012202135721691 := by
  refine fastPratt 47584136679389021538735560802344155567012202135721691 3 175 [2, 3, 3, 3, 3, 5, 23, 292243711, 8739853750281926936638413991624895465233] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime292243711 | exact ecPrime8739853750281926936638413991624895465233

public theorem primeLeaf : Nat.Prime 47584136679389021538735560802344155567012202135721691 := ecPrime47584136679389021538735560802344155567012202135721691

end TailCertificate.DNew.P2120F3

public theorem TailCertificate.DNew.prime_47584136679389021538735560802344155567012202135721691 : Nat.Prime 47584136679389021538735560802344155567012202135721691 := TailCertificate.DNew.P2120F3.primeLeaf

#print axioms TailCertificate.DNew.prime_47584136679389021538735560802344155567012202135721691

