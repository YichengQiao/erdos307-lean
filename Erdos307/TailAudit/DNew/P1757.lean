module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1757F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime449 : Nat.Prime 449 := by norm_num

private theorem ecPrime1291 : Nat.Prime 1291 := by norm_num

private theorem ecPrime349855217654369465044939 : Nat.Prime 349855217654369465044939 := by
  refine blsCheck 349855217654369465044939 44657175702359490589180 246934734 16867229 5737517 16867228 28 [2, 3, 71, 449, 1291] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime449 | exact ecPrime1291

public theorem primeLeaf : Nat.Prime 349855217654369465044939 := ecPrime349855217654369465044939

end TailCertificate.DNew.P1757F0

public theorem TailCertificate.DNew.prime_349855217654369465044939 : Nat.Prime 349855217654369465044939 := TailCertificate.DNew.P1757F0.primeLeaf

#print axioms TailCertificate.DNew.prime_349855217654369465044939


namespace TailCertificate.DNew.P1757F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime23677 : Nat.Prime 23677 := by norm_num

private theorem ecPrime81409 : Nat.Prime 81409 := by norm_num

private theorem ecPrime937877 : Nat.Prime 937877 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime823 : Nat.Prime 823 := by norm_num

private theorem ecPrime1022167 : Nat.Prime 1022167 := by
  refine fastPratt 1022167 3 20 [2, 3, 3, 3, 23, 823] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime823

private theorem ecPrime1879727687255988974672074290493087867950135519997885103245154955970120570924042251176331637 : Nat.Prime 1879727687255988974672074290493087867950135519997885103245154955970120570924042251176331637 := by
  refine blsCheck 1879727687255988974672074290493087867950135519997885103245154955970120570924042251176331637 1620100034855206897664457587131629964822067638284138878347118853127394115577009331096479160 1839253879988829404825663050668 1108178956056873497972096776307 555663124464518611386006602315 1108178956056873497972096776305 101 [2, 2, 3, 3, 3, 3, 47, 163, 401, 23677, 81409, 937877, 1022167] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime47 | exact ecPrime163 | exact ecPrime401 | exact ecPrime23677 | exact ecPrime81409 | exact ecPrime937877 | exact ecPrime1022167

public theorem primeLeaf : Nat.Prime 1879727687255988974672074290493087867950135519997885103245154955970120570924042251176331637 := ecPrime1879727687255988974672074290493087867950135519997885103245154955970120570924042251176331637

end TailCertificate.DNew.P1757F1

public theorem TailCertificate.DNew.prime_1879727687255988974672074290493087867950135519997885103245154955970120570924042251176331637 : Nat.Prime 1879727687255988974672074290493087867950135519997885103245154955970120570924042251176331637 := TailCertificate.DNew.P1757F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1879727687255988974672074290493087867950135519997885103245154955970120570924042251176331637

