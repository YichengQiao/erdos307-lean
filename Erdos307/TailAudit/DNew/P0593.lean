module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0593F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime569 : Nat.Prime 569 := by norm_num

private theorem ecPrime11745207665076504877249 : Nat.Prime 11745207665076504877249 := by
  refine blsCheck 11745207665076504877249 8093974869255075589764 24362304 3769463 19789006 3769452 25 [2, 2, 2, 2, 2, 2, 3, 223, 569] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime223 | exact ecPrime569

public theorem primeLeaf : Nat.Prime 11745207665076504877249 := ecPrime11745207665076504877249

end TailCertificate.DNew.P0593F0

public theorem TailCertificate.DNew.prime_11745207665076504877249 : Nat.Prime 11745207665076504877249 := TailCertificate.DNew.P0593F0.primeLeaf

#print axioms TailCertificate.DNew.prime_11745207665076504877249


namespace TailCertificate.DNew.P0593F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1811 : Nat.Prime 1811 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime1721 : Nat.Prime 1721 := by norm_num

private theorem ecPrime3648521 : Nat.Prime 3648521 := by
  refine fastPratt 3648521 3 22 [2, 2, 2, 5, 53, 1721] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime53 | exact ecPrime1721

private theorem ecPrime3453007512839607490253908111 : Nat.Prime 3453007512839607490253908111 := by
  refine blsCheck 3453007512839607490253908111 3046629575595449375878267964 2576913897090 2559525528569 519 2559525528568 42 [2, 3, 5, 13, 1811, 3648521] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime1811 | exact ecPrime3648521

public theorem primeLeaf : Nat.Prime 3453007512839607490253908111 := ecPrime3453007512839607490253908111

end TailCertificate.DNew.P0593F1

public theorem TailCertificate.DNew.prime_3453007512839607490253908111 : Nat.Prime 3453007512839607490253908111 := TailCertificate.DNew.P0593F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3453007512839607490253908111


namespace TailCertificate.DNew.P0593F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime577 : Nat.Prime 577 := by norm_num

private theorem ecPrime4861 : Nat.Prime 4861 := by norm_num

private theorem ecPrime683 : Nat.Prime 683 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime4001 : Nat.Prime 4001 := by norm_num

private theorem ecPrime270211537 : Nat.Prime 270211537 := by
  refine fastPratt 270211537 5 29 [2, 2, 2, 2, 3, 3, 7, 67, 4001] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime67 | exact ecPrime4001

private theorem ecPrime369108959543 : Nat.Prime 369108959543 := by
  refine fastPratt 369108959543 5 39 [2, 683, 270211537] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime683 | exact ecPrime270211537

private theorem ecPrime21149357540098734560020748022739359649439260026993670489 : Nat.Prime 21149357540098734560020748022739359649439260026993670489 := by
  refine blsCheck 21149357540098734560020748022739359649439260026993670489 10807857181245225719329962970450797162102967462057274193 24846616857583866504 24442709846490209099 34258051117691662 24442709846490209098 65 [2, 2, 2, 3, 577, 4861, 369108959543] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime577 | exact ecPrime4861 | exact ecPrime369108959543

private theorem ecPrime253792290481184814720248976272872315793271120323924045869 : Nat.Prime 253792290481184814720248976272872315793271120323924045869 := by
  refine fastPratt 253792290481184814720248976272872315793271120323924045869 2 188 [2, 2, 3, 21149357540098734560020748022739359649439260026993670489] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime21149357540098734560020748022739359649439260026993670489

public theorem primeLeaf : Nat.Prime 253792290481184814720248976272872315793271120323924045869 := ecPrime253792290481184814720248976272872315793271120323924045869

end TailCertificate.DNew.P0593F2

public theorem TailCertificate.DNew.prime_253792290481184814720248976272872315793271120323924045869 : Nat.Prime 253792290481184814720248976272872315793271120323924045869 := TailCertificate.DNew.P0593F2.primeLeaf

#print axioms TailCertificate.DNew.prime_253792290481184814720248976272872315793271120323924045869

