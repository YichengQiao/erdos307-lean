module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2494F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime881 : Nat.Prime 881 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime80173 : Nat.Prime 80173 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime190711 : Nat.Prime 190711 := by norm_num

private theorem ecPrime145321783 : Nat.Prime 145321783 := by
  refine fastPratt 145321783 19 28 [2, 3, 127, 190711] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime127 | exact ecPrime190711

private theorem ecPrime553859690717523943 : Nat.Prime 553859690717523943 := by
  refine fastPratt 553859690717523943 3 59 [2, 3, 3, 19, 139, 80173, 145321783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime139 | exact ecPrime80173 | exact ecPrime145321783

private theorem ecPrime2927702325132831562699 : Nat.Prime 2927702325132831562699 := by
  refine fastPratt 2927702325132831562699 2 72 [2, 3, 881, 553859690717523943] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime881 | exact ecPrime553859690717523943

public theorem primeLeaf : Nat.Prime 2927702325132831562699 := ecPrime2927702325132831562699

end TailCertificate.DNew.P2494F0

public theorem TailCertificate.DNew.prime_2927702325132831562699 : Nat.Prime 2927702325132831562699 := TailCertificate.DNew.P2494F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2927702325132831562699


namespace TailCertificate.DNew.P2494F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime153949 : Nat.Prime 153949 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime958183 : Nat.Prime 958183 := by norm_num

private theorem ecPrime655397173 : Nat.Prime 655397173 := by
  refine fastPratt 655397173 2 30 [2, 2, 3, 3, 19, 958183] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime958183

private theorem ecPrime605386436317063 : Nat.Prime 605386436317063 := by
  refine fastPratt 605386436317063 3 50 [2, 3, 153949, 655397173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime153949 | exact ecPrime655397173

private theorem ecPrime65281122080982497868719146962640190143 : Nat.Prime 65281122080982497868719146962640190143 := by
  refine blsCheck 65281122080982497868719146962640190143 51236774367651624730550363640528207345 461304464473602006 355011834812165521 306 355011834812165520 59 [2, 3, 127, 605386436317063] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime127 | exact ecPrime605386436317063

public theorem primeLeaf : Nat.Prime 65281122080982497868719146962640190143 := ecPrime65281122080982497868719146962640190143

end TailCertificate.DNew.P2494F1

public theorem TailCertificate.DNew.prime_65281122080982497868719146962640190143 : Nat.Prime 65281122080982497868719146962640190143 := TailCertificate.DNew.P2494F1.primeLeaf

#print axioms TailCertificate.DNew.prime_65281122080982497868719146962640190143


namespace TailCertificate.DNew.P2494F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime1093 : Nat.Prime 1093 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime21341 : Nat.Prime 21341 := by norm_num

private theorem ecPrime7426669 : Nat.Prime 7426669 := by
  refine fastPratt 7426669 2 23 [2, 2, 3, 29, 21341] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime21341

private theorem ecPrime2444464745222865673368598784726134643578995837962587 : Nat.Prime 2444464745222865673368598784726134643578995837962587 := by
  refine blsCheck 2444464745222865673368598784726134643578995837962587 214078529467426008681506154269182844294853377201134 28170165605770809474 13410345398815111699 3080384843885 13410345398815111698 65 [2, 3, 7, 7, 31, 31, 71, 173, 1093, 7426669] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime31 | exact ecPrime71 | exact ecPrime173 | exact ecPrime1093 | exact ecPrime7426669

public theorem primeLeaf : Nat.Prime 2444464745222865673368598784726134643578995837962587 := ecPrime2444464745222865673368598784726134643578995837962587

end TailCertificate.DNew.P2494F2

public theorem TailCertificate.DNew.prime_2444464745222865673368598784726134643578995837962587 : Nat.Prime 2444464745222865673368598784726134643578995837962587 := TailCertificate.DNew.P2494F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2444464745222865673368598784726134643578995837962587

