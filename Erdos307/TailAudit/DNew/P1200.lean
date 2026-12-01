module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1200F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime20107 : Nat.Prime 20107 := by norm_num

private theorem ecPrime48541 : Nat.Prime 48541 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime169753 : Nat.Prime 169753 := by norm_num

private theorem ecPrime5771603 : Nat.Prime 5771603 := by
  refine fastPratt 5771603 2 23 [2, 17, 169753] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime169753

private theorem ecPrime1500616781 : Nat.Prime 1500616781 := by
  refine fastPratt 1500616781 2 31 [2, 2, 5, 13, 5771603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime5771603

private theorem ecPrime19867050740489794208075733305072940833218543033101919 : Nat.Prime 19867050740489794208075733305072940833218543033101919 := by
  refine blsCheck 19867050740489794208075733305072940833218543033101919 9309934473054896083800979140453443513808350964634921 79089632135346838338 56134760157444859415 3176100892892 56134760157444859414 67 [2, 3, 3, 3, 20107, 48541, 1500616781] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime20107 | exact ecPrime48541 | exact ecPrime1500616781

public theorem primeLeaf : Nat.Prime 19867050740489794208075733305072940833218543033101919 := ecPrime19867050740489794208075733305072940833218543033101919

end TailCertificate.DNew.P1200F0

public theorem TailCertificate.DNew.prime_19867050740489794208075733305072940833218543033101919 : Nat.Prime 19867050740489794208075733305072940833218543033101919 := TailCertificate.DNew.P1200F0.primeLeaf

#print axioms TailCertificate.DNew.prime_19867050740489794208075733305072940833218543033101919


namespace TailCertificate.DNew.P1200F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime941 : Nat.Prime 941 := by norm_num

private theorem ecPrime3079 : Nat.Prime 3079 := by norm_num

private theorem ecPrime120067 : Nat.Prime 120067 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1013 : Nat.Prime 1013 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime5323 : Nat.Prime 5323 := by norm_num

private theorem ecPrime47293 : Nat.Prime 47293 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime643 : Nat.Prime 643 := by norm_num

private theorem ecPrime5059 : Nat.Prime 5059 := by norm_num

private theorem ecPrime367 : Nat.Prime 367 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime709 : Nat.Prime 709 := by norm_num

private theorem ecPrime7019101 : Nat.Prime 7019101 := by
  refine fastPratt 7019101 7 23 [2, 2, 3, 3, 5, 5, 11, 709] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime709

private theorem ecPrime10304040269 : Nat.Prime 10304040269 := by
  refine fastPratt 10304040269 2 34 [2, 2, 367, 7019101] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime367 | exact ecPrime7019101

private theorem ecPrime22926581386915716253 : Nat.Prime 22926581386915716253 := by
  refine fastPratt 22926581386915716253 2 65 [2, 2, 3, 3, 19, 643, 5059, 10304040269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime643 | exact ecPrime5059 | exact ecPrime10304040269

private theorem ecPrime958077673238992995679702340723 : Nat.Prime 958077673238992995679702340723 := by
  refine fastPratt 958077673238992995679702340723 2 100 [2, 83, 5323, 47293, 22926581386915716253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime83 | exact ecPrime5323 | exact ecPrime47293 | exact ecPrime22926581386915716253

private theorem ecPrime157226294644558184549013232326688639 : Nat.Prime 157226294644558184549013232326688639 := by
  refine fastPratt 157226294644558184549013232326688639 3 117 [2, 3, 3, 3, 3, 1013, 958077673238992995679702340723] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1013 | exact ecPrime958077673238992995679702340723

private theorem ecPrime251146994013431461671211776789359364393041 : Nat.Prime 251146994013431461671211776789359364393041 := by
  refine fastPratt 251146994013431461671211776789359364393041 3 138 [2, 2, 2, 2, 5, 41, 487, 157226294644558184549013232326688639] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime41 | exact ecPrime487 | exact ecPrime157226294644558184549013232326688639

private theorem ecPrime349470842972953871150354225804115218626115401888316933 : Nat.Prime 349470842972953871150354225804115218626115401888316933 := by
  refine fastPratt 349470842972953871150354225804115218626115401888316933 2 178 [2, 2, 941, 3079, 120067, 251146994013431461671211776789359364393041] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime941 | exact ecPrime3079 | exact ecPrime120067 | exact ecPrime251146994013431461671211776789359364393041

public theorem primeLeaf : Nat.Prime 349470842972953871150354225804115218626115401888316933 := ecPrime349470842972953871150354225804115218626115401888316933

end TailCertificate.DNew.P1200F1

public theorem TailCertificate.DNew.prime_349470842972953871150354225804115218626115401888316933 : Nat.Prime 349470842972953871150354225804115218626115401888316933 := TailCertificate.DNew.P1200F1.primeLeaf

#print axioms TailCertificate.DNew.prime_349470842972953871150354225804115218626115401888316933

