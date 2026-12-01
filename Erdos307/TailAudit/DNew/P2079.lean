module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2079F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime51449 : Nat.Prime 51449 := by norm_num

public theorem primeLeaf : Nat.Prime 51449 := ecPrime51449

end TailCertificate.DNew.P2079F0

public theorem TailCertificate.DNew.prime_51449 : Nat.Prime 51449 := TailCertificate.DNew.P2079F0.primeLeaf

#print axioms TailCertificate.DNew.prime_51449


namespace TailCertificate.DNew.P2079F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime917641 : Nat.Prime 917641 := by norm_num

public theorem primeLeaf : Nat.Prime 917641 := ecPrime917641

end TailCertificate.DNew.P2079F1

public theorem TailCertificate.DNew.prime_917641 : Nat.Prime 917641 := TailCertificate.DNew.P2079F1.primeLeaf

#print axioms TailCertificate.DNew.prime_917641


namespace TailCertificate.DNew.P2079F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime5399 : Nat.Prime 5399 := by norm_num

private theorem ecPrime3671321 : Nat.Prime 3671321 := by
  refine fastPratt 3671321 3 22 [2, 2, 2, 5, 17, 5399] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime5399

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1033 : Nat.Prime 1033 := by norm_num

private theorem ecPrime1483 : Nat.Prime 1483 := by norm_num

private theorem ecPrime6127757 : Nat.Prime 6127757 := by
  refine fastPratt 6127757 2 23 [2, 2, 1033, 1483] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1033 | exact ecPrime1483

private theorem ecPrime159321683 : Nat.Prime 159321683 := by
  refine fastPratt 159321683 2 28 [2, 13, 6127757] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime6127757

private theorem ecPrime1960373615971876669 : Nat.Prime 1960373615971876669 := by
  refine fastPratt 1960373615971876669 2 61 [2, 2, 3, 3, 23, 23, 47, 59, 233, 159321683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime47 | exact ecPrime59 | exact ecPrime233 | exact ecPrime159321683

private theorem ecPrime14394321648326972448619499 : Nat.Prime 14394321648326972448619499 := by
  refine fastPratt 14394321648326972448619499 2 84 [2, 3671321, 1960373615971876669] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3671321 | exact ecPrime1960373615971876669

public theorem primeLeaf : Nat.Prime 14394321648326972448619499 := ecPrime14394321648326972448619499

end TailCertificate.DNew.P2079F2

public theorem TailCertificate.DNew.prime_14394321648326972448619499 : Nat.Prime 14394321648326972448619499 := TailCertificate.DNew.P2079F2.primeLeaf

#print axioms TailCertificate.DNew.prime_14394321648326972448619499


namespace TailCertificate.DNew.P2079F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime263 : Nat.Prime 263 := by norm_num

private theorem ecPrime6871 : Nat.Prime 6871 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime8171 : Nat.Prime 8171 := by norm_num

private theorem ecPrime5785069 : Nat.Prime 5785069 := by
  refine fastPratt 5785069 2 23 [2, 2, 3, 59, 8171] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime8171

private theorem ecPrime4442932993 : Nat.Prime 4442932993 := by
  refine fastPratt 4442932993 10 33 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5785069] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5785069

private theorem ecPrime2932335775381 : Nat.Prime 2932335775381 := by
  refine fastPratt 2932335775381 7 42 [2, 2, 3, 5, 11, 4442932993] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime4442932993

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime3491 : Nat.Prime 3491 := by norm_num

private theorem ecPrime21067 : Nat.Prime 21067 := by norm_num

private theorem ecPrime272507 : Nat.Prime 272507 := by norm_num

private theorem ecPrime49219116340194674941 : Nat.Prime 49219116340194674941 := by
  refine fastPratt 49219116340194674941 18 66 [2, 2, 3, 5, 11, 61, 61, 3491, 21067, 272507] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime61 | exact ecPrime3491 | exact ecPrime21067 | exact ecPrime272507

private theorem ecPrime13705541017895236278491638361680105688288547014153594581230367920380807 : Nat.Prime 13705541017895236278491638361680105688288547014153594581230367920380807 := by
  refine partialOrder 13705541017895236278491638361680105688288547014153594581230367920380807 12877279994551798557925488209272559818708418546539550152690044501162116 3651331332845695599159654508129533184462 132 [2, 7, 263, 6871, 2932335775381, 49219116340194674941] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime263 | exact ecPrime6871 | exact ecPrime2932335775381 | exact ecPrime49219116340194674941

public theorem primeLeaf : Nat.Prime 13705541017895236278491638361680105688288547014153594581230367920380807 := ecPrime13705541017895236278491638361680105688288547014153594581230367920380807

end TailCertificate.DNew.P2079F3

public theorem TailCertificate.DNew.prime_13705541017895236278491638361680105688288547014153594581230367920380807 : Nat.Prime 13705541017895236278491638361680105688288547014153594581230367920380807 := TailCertificate.DNew.P2079F3.primeLeaf

#print axioms TailCertificate.DNew.prime_13705541017895236278491638361680105688288547014153594581230367920380807

