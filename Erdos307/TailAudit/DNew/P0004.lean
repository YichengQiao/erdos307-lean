module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0004F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime19531 : Nat.Prime 19531 := by norm_num

public theorem primeLeaf : Nat.Prime 19531 := ecPrime19531

end TailCertificate.DNew.P0004F0

public theorem TailCertificate.DNew.prime_19531 : Nat.Prime 19531 := TailCertificate.DNew.P0004F0.primeLeaf

#print axioms TailCertificate.DNew.prime_19531


namespace TailCertificate.DNew.P0004F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime2753 : Nat.Prime 2753 := by norm_num

private theorem ecPrime121853 : Nat.Prime 121853 := by norm_num

private theorem ecPrime739926850538344550726503 : Nat.Prime 739926850538344550726503 := by
  refine partialOrder 739926850538344550726503 655014406400480261030895 9498251503026 44 [2, 3, 3, 11, 11, 13, 2753, 121853] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime13 | exact ecPrime2753 | exact ecPrime121853

public theorem primeLeaf : Nat.Prime 739926850538344550726503 := ecPrime739926850538344550726503

end TailCertificate.DNew.P0004F1

public theorem TailCertificate.DNew.prime_739926850538344550726503 : Nat.Prime 739926850538344550726503 := TailCertificate.DNew.P0004F1.primeLeaf

#print axioms TailCertificate.DNew.prime_739926850538344550726503


namespace TailCertificate.DNew.P0004F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime409 : Nat.Prime 409 := by norm_num

private theorem ecPrime2843 : Nat.Prime 2843 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime544813 : Nat.Prime 544813 := by norm_num

private theorem ecPrime102938415569564014179114113 : Nat.Prime 102938415569564014179114113 := by
  refine blsCheck 102938415569564014179114113 38409504383817207972411575 12482755456 4458174415 660627 4458174414 34 [2, 2, 2, 2, 2, 2, 2, 179, 544813] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime179 | exact ecPrime544813

private theorem ecPrime529293286200848683853090443663380883 : Nat.Prime 529293286200848683853090443663380883 := by
  refine fastPratt 529293286200848683853090443663380883 2 119 [2, 3, 11, 67, 409, 2843, 102938415569564014179114113] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime67 | exact ecPrime409 | exact ecPrime2843 | exact ecPrime102938415569564014179114113

public theorem primeLeaf : Nat.Prime 529293286200848683853090443663380883 := ecPrime529293286200848683853090443663380883

end TailCertificate.DNew.P0004F2

public theorem TailCertificate.DNew.prime_529293286200848683853090443663380883 : Nat.Prime 529293286200848683853090443663380883 := TailCertificate.DNew.P0004F2.primeLeaf

#print axioms TailCertificate.DNew.prime_529293286200848683853090443663380883


namespace TailCertificate.DNew.P0004F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime4751 : Nat.Prime 4751 := by norm_num

private theorem ecPrime24967 : Nat.Prime 24967 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime1303 : Nat.Prime 1303 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime48025631 : Nat.Prime 48025631 := by
  refine fastPratt 48025631 11 26 [2, 5, 37, 293, 443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37 | exact ecPrime293 | exact ecPrime443

private theorem ecPrime38797986259661 : Nat.Prime 38797986259661 := by
  refine fastPratt 38797986259661 7 46 [2, 2, 5, 31, 1303, 48025631] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime1303 | exact ecPrime48025631

private theorem ecPrime1703799444251133719068186535813277238376097577 : Nat.Prime 1703799444251133719068186535813277238376097577 := by
  refine partialOrder 1703799444251133719068186535813277238376097577 838625848559279714662607826873684421856894319 4086707382540600317860056 82 [2, 2, 2, 3, 37, 4751, 24967, 38797986259661] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime4751 | exact ecPrime24967 | exact ecPrime38797986259661

public theorem primeLeaf : Nat.Prime 1703799444251133719068186535813277238376097577 := ecPrime1703799444251133719068186535813277238376097577

end TailCertificate.DNew.P0004F3

public theorem TailCertificate.DNew.prime_1703799444251133719068186535813277238376097577 : Nat.Prime 1703799444251133719068186535813277238376097577 := TailCertificate.DNew.P0004F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1703799444251133719068186535813277238376097577

