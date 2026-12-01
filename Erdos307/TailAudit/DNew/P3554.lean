module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3554F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime944039 : Nat.Prime 944039 := by norm_num

public theorem primeLeaf : Nat.Prime 944039 := ecPrime944039

end TailCertificate.DNew.P3554F0

public theorem TailCertificate.DNew.prime_944039 : Nat.Prime 944039 := TailCertificate.DNew.P3554F0.primeLeaf

#print axioms TailCertificate.DNew.prime_944039


namespace TailCertificate.DNew.P3554F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime34511 : Nat.Prime 34511 := by norm_num

private theorem ecPrime341865967 : Nat.Prime 341865967 := by
  refine fastPratt 341865967 3 29 [2, 3, 13, 127, 34511] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime127 | exact ecPrime34511

public theorem primeLeaf : Nat.Prime 341865967 := ecPrime341865967

end TailCertificate.DNew.P3554F1

public theorem TailCertificate.DNew.prime_341865967 : Nat.Prime 341865967 := TailCertificate.DNew.P3554F1.primeLeaf

#print axioms TailCertificate.DNew.prime_341865967


namespace TailCertificate.DNew.P3554F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime249187 : Nat.Prime 249187 := by norm_num

private theorem ecPrime17443091 : Nat.Prime 17443091 := by
  refine fastPratt 17443091 2 25 [2, 5, 7, 249187] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime249187

private theorem ecPrime139544729 : Nat.Prime 139544729 := by
  refine fastPratt 139544729 3 28 [2, 2, 2, 17443091] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17443091

private theorem ecPrime404466136080183873348079669019471 : Nat.Prime 404466136080183873348079669019471 := by
  refine blsCheck 404466136080183873348079669019471 310848238277062191709961401822615 8147138989964590 762340467865693 6 762340467865692 53 [2, 5, 7, 11, 11, 61, 113, 139544729] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime61 | exact ecPrime113 | exact ecPrime139544729

public theorem primeLeaf : Nat.Prime 404466136080183873348079669019471 := ecPrime404466136080183873348079669019471

end TailCertificate.DNew.P3554F2

public theorem TailCertificate.DNew.prime_404466136080183873348079669019471 : Nat.Prime 404466136080183873348079669019471 := TailCertificate.DNew.P3554F2.primeLeaf

#print axioms TailCertificate.DNew.prime_404466136080183873348079669019471


namespace TailCertificate.DNew.P3554F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime10399 : Nat.Prime 10399 := by norm_num

private theorem ecPrime21557 : Nat.Prime 21557 := by norm_num

private theorem ecPrime11786840116895119 : Nat.Prime 11786840116895119 := by
  refine fastPratt 11786840116895119 12 54 [2, 3, 11, 43, 97, 191, 10399, 21557] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime43 | exact ecPrime97 | exact ecPrime191 | exact ecPrime10399 | exact ecPrime21557

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime1279 : Nat.Prime 1279 := by norm_num

private theorem ecPrime1637 : Nat.Prime 1637 := by norm_num

private theorem ecPrime10273 : Nat.Prime 10273 := by norm_num

private theorem ecPrime1664227 : Nat.Prime 1664227 := by
  refine fastPratt 1664227 2 21 [2, 3, 3, 3, 3, 10273] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime10273

private theorem ecPrime1350745894087502369556789112747770634498569025747 : Nat.Prime 1350745894087502369556789112747770634498569025747 := by
  refine blsCheck 1350745894087502369556789112747770634498569025747 573786610760370225784455845235856065807308641557 430403805337080162 416277034409453633 7291576746300 416277034409453632 59 [2, 3, 7, 17, 173, 1279, 1637, 1664227] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime173 | exact ecPrime1279 | exact ecPrime1637 | exact ecPrime1664227

private theorem ecPrime4871833923001553168058259406873768665934982663794559328769346441259 : Nat.Prime 4871833923001553168058259406873768665934982663794559328769346441259 := by
  refine fastPratt 4871833923001553168058259406873768665934982663794559328769346441259 2 222 [2, 3, 3, 17, 11786840116895119, 1350745894087502369556789112747770634498569025747] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime11786840116895119 | exact ecPrime1350745894087502369556789112747770634498569025747

public theorem primeLeaf : Nat.Prime 4871833923001553168058259406873768665934982663794559328769346441259 := ecPrime4871833923001553168058259406873768665934982663794559328769346441259

end TailCertificate.DNew.P3554F3

public theorem TailCertificate.DNew.prime_4871833923001553168058259406873768665934982663794559328769346441259 : Nat.Prime 4871833923001553168058259406873768665934982663794559328769346441259 := TailCertificate.DNew.P3554F3.primeLeaf

#print axioms TailCertificate.DNew.prime_4871833923001553168058259406873768665934982663794559328769346441259

