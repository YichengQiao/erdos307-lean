module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0169F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime20219 : Nat.Prime 20219 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime11149 : Nat.Prime 11149 := by norm_num

private theorem ecPrime25679 : Nat.Prime 25679 := by norm_num

private theorem ecPrime785044262495681 : Nat.Prime 785044262495681 := by
  refine fastPratt 785044262495681 3 50 [2, 2, 2, 2, 2, 2, 5, 11, 19, 41, 11149, 25679] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime19 | exact ecPrime41 | exact ecPrime11149 | exact ecPrime25679

private theorem ecPrime63332511674166694814611 : Nat.Prime 63332511674166694814611 := by
  refine fastPratt 63332511674166694814611 11 76 [2, 3, 5, 7, 19, 20219, 785044262495681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime19 | exact ecPrime20219 | exact ecPrime785044262495681

public theorem primeLeaf : Nat.Prime 63332511674166694814611 := ecPrime63332511674166694814611

end TailCertificate.DNew.P0169F0

public theorem TailCertificate.DNew.prime_63332511674166694814611 : Nat.Prime 63332511674166694814611 := TailCertificate.DNew.P0169F0.primeLeaf

#print axioms TailCertificate.DNew.prime_63332511674166694814611


namespace TailCertificate.DNew.P0169F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime431 : Nat.Prime 431 := by norm_num

private theorem ecPrime21517 : Nat.Prime 21517 := by norm_num

private theorem ecPrime56921 : Nat.Prime 56921 := by norm_num

private theorem ecPrime115331 : Nat.Prime 115331 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime244889 : Nat.Prime 244889 := by norm_num

private theorem ecPrime2938669 : Nat.Prime 2938669 := by
  refine fastPratt 2938669 2 22 [2, 2, 3, 244889] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime244889

private theorem ecPrime152810789 : Nat.Prime 152810789 := by
  refine fastPratt 152810789 3 28 [2, 2, 13, 2938669] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime2938669

private theorem ecPrime1361703490467712535266400591405883196524682149419681379181327584324418477513737657022459 : Nat.Prime 1361703490467712535266400591405883196524682149419681379181327584324418477513737657022459 := by
  refine blsCheck 1361703490467712535266400591405883196524682149419681379181327584324418477513737657022459 668234108156293874032473693816440910205073034071630454980551718004908595458622289893748 373820519229129670364987813646 325716974713763905036519827025 9744426360197082772089026963 325716974713763905036519827024 99 [2, 3, 37, 181, 431, 21517, 56921, 115331, 152810789] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime181 | exact ecPrime431 | exact ecPrime21517 | exact ecPrime56921 | exact ecPrime115331 | exact ecPrime152810789

public theorem primeLeaf : Nat.Prime 1361703490467712535266400591405883196524682149419681379181327584324418477513737657022459 := ecPrime1361703490467712535266400591405883196524682149419681379181327584324418477513737657022459

end TailCertificate.DNew.P0169F1

public theorem TailCertificate.DNew.prime_1361703490467712535266400591405883196524682149419681379181327584324418477513737657022459 : Nat.Prime 1361703490467712535266400591405883196524682149419681379181327584324418477513737657022459 := TailCertificate.DNew.P0169F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1361703490467712535266400591405883196524682149419681379181327584324418477513737657022459

