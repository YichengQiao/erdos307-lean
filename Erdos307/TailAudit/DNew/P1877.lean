module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1877F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13121 : Nat.Prime 13121 := by norm_num

private theorem ecPrime28493 : Nat.Prime 28493 := by norm_num

private theorem ecPrime1495426613 : Nat.Prime 1495426613 := by
  refine fastPratt 1495426613 2 31 [2, 2, 13121, 28493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13121 | exact ecPrime28493

public theorem primeLeaf : Nat.Prime 1495426613 := ecPrime1495426613

end TailCertificate.DNew.P1877F0

public theorem TailCertificate.DNew.prime_1495426613 : Nat.Prime 1495426613 := TailCertificate.DNew.P1877F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1495426613


namespace TailCertificate.DNew.P1877F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime617 : Nat.Prime 617 := by norm_num

private theorem ecPrime290219 : Nat.Prime 290219 := by norm_num

private theorem ecPrime10743907381 : Nat.Prime 10743907381 := by
  refine fastPratt 10743907381 2 34 [2, 2, 3, 5, 617, 290219] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime617 | exact ecPrime290219

public theorem primeLeaf : Nat.Prime 10743907381 := ecPrime10743907381

end TailCertificate.DNew.P1877F1

public theorem TailCertificate.DNew.prime_10743907381 : Nat.Prime 10743907381 := TailCertificate.DNew.P1877F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10743907381


namespace TailCertificate.DNew.P1877F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime887 : Nat.Prime 887 := by norm_num

private theorem ecPrime2657 : Nat.Prime 2657 := by norm_num

private theorem ecPrime538147 : Nat.Prime 538147 := by norm_num

private theorem ecPrime2859713159 : Nat.Prime 2859713159 := by
  refine fastPratt 2859713159 7 32 [2, 2657, 538147] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2657 | exact ecPrime538147

private theorem ecPrime131901409745717 : Nat.Prime 131901409745717 := by
  refine fastPratt 131901409745717 2 47 [2, 2, 13, 887, 2859713159] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime887 | exact ecPrime2859713159

public theorem primeLeaf : Nat.Prime 131901409745717 := ecPrime131901409745717

end TailCertificate.DNew.P1877F2

public theorem TailCertificate.DNew.prime_131901409745717 : Nat.Prime 131901409745717 := TailCertificate.DNew.P1877F2.primeLeaf

#print axioms TailCertificate.DNew.prime_131901409745717


namespace TailCertificate.DNew.P1877F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime571 : Nat.Prime 571 := by norm_num

private theorem ecPrime881 : Nat.Prime 881 := by norm_num

private theorem ecPrime650581 : Nat.Prime 650581 := by norm_num

private theorem ecPrime7806973 : Nat.Prime 7806973 := by
  refine fastPratt 7806973 2 23 [2, 2, 3, 650581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime650581

private theorem ecPrime82535318557 : Nat.Prime 82535318557 := by
  refine fastPratt 82535318557 2 37 [2, 2, 3, 881, 7806973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime881 | exact ecPrime7806973

private theorem ecPrime282766001376283 : Nat.Prime 282766001376283 := by
  refine fastPratt 282766001376283 2 49 [2, 3, 571, 82535318557] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime571 | exact ecPrime82535318557

public theorem primeLeaf : Nat.Prime 282766001376283 := ecPrime282766001376283

end TailCertificate.DNew.P1877F3

public theorem TailCertificate.DNew.prime_282766001376283 : Nat.Prime 282766001376283 := TailCertificate.DNew.P1877F3.primeLeaf

#print axioms TailCertificate.DNew.prime_282766001376283


namespace TailCertificate.DNew.P1877F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime839921 : Nat.Prime 839921 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime15383 : Nat.Prime 15383 := by norm_num

private theorem ecPrime8535934403 : Nat.Prime 8535934403 := by
  refine fastPratt 8535934403 2 33 [2, 41, 67, 101, 15383] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime67 | exact ecPrime101 | exact ecPrime15383

private theorem ecPrime59329353840919330328104210219 : Nat.Prime 59329353840919330328104210219 := by
  refine partialOrder 59329353840919330328104210219 25065433191041263177454855020 3742484512164529086 62 [2, 3, 3, 29, 839921, 8535934403] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime839921 | exact ecPrime8535934403

public theorem primeLeaf : Nat.Prime 59329353840919330328104210219 := ecPrime59329353840919330328104210219

end TailCertificate.DNew.P1877F4

public theorem TailCertificate.DNew.prime_59329353840919330328104210219 : Nat.Prime 59329353840919330328104210219 := TailCertificate.DNew.P1877F4.primeLeaf

#print axioms TailCertificate.DNew.prime_59329353840919330328104210219


namespace TailCertificate.DNew.P1877F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime10169 : Nat.Prime 10169 := by norm_num

private theorem ecPrime519413 : Nat.Prime 519413 := by norm_num

private theorem ecPrime16621217 : Nat.Prime 16621217 := by
  refine fastPratt 16621217 3 24 [2, 2, 2, 2, 2, 519413] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime519413

private theorem ecPrime18930369435377 : Nat.Prime 18930369435377 := by
  refine fastPratt 18930369435377 3 45 [2, 2, 2, 2, 7, 10169, 16621217] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime10169 | exact ecPrime16621217

private theorem ecPrime288990944440718013339789384371573 : Nat.Prime 288990944440718013339789384371573 := by
  refine blsCheck 288990944440718013339789384371573 65042831680800858308794517927704 75721477741508 60805127373801 50401 60805127373800 47 [2, 2, 18930369435377] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime18930369435377

public theorem primeLeaf : Nat.Prime 288990944440718013339789384371573 := ecPrime288990944440718013339789384371573

end TailCertificate.DNew.P1877F5

public theorem TailCertificate.DNew.prime_288990944440718013339789384371573 : Nat.Prime 288990944440718013339789384371573 := TailCertificate.DNew.P1877F5.primeLeaf

#print axioms TailCertificate.DNew.prime_288990944440718013339789384371573

