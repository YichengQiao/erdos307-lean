module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1122F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime13727321 : Nat.Prime 13727321 := by
  refine fastPratt 13727321 3 24 [2, 2, 2, 5, 23, 43, 347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime43 | exact ecPrime347

public theorem primeLeaf : Nat.Prime 13727321 := ecPrime13727321

end TailCertificate.DNew.P1122F0

public theorem TailCertificate.DNew.prime_13727321 : Nat.Prime 13727321 := TailCertificate.DNew.P1122F0.primeLeaf

#print axioms TailCertificate.DNew.prime_13727321


namespace TailCertificate.DNew.P1122F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime3469 : Nat.Prime 3469 := by norm_num

private theorem ecPrime369851 : Nat.Prime 369851 := by norm_num

private theorem ecPrime1826430759526213 : Nat.Prime 1826430759526213 := by
  refine fastPratt 1826430759526213 14 51 [2, 2, 3, 3, 3, 7, 7, 269, 3469, 369851] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime269 | exact ecPrime3469 | exact ecPrime369851

public theorem primeLeaf : Nat.Prime 1826430759526213 := ecPrime1826430759526213

end TailCertificate.DNew.P1122F1

public theorem TailCertificate.DNew.prime_1826430759526213 : Nat.Prime 1826430759526213 := TailCertificate.DNew.P1122F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1826430759526213


namespace TailCertificate.DNew.P1122F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime439 : Nat.Prime 439 := by norm_num

private theorem ecPrime5881 : Nat.Prime 5881 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime157917953 : Nat.Prime 157917953 := by
  refine fastPratt 157917953 3 28 [2, 2, 2, 2, 2, 2, 2, 2, 53, 103, 113] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime103 | exact ecPrime113

private theorem ecPrime447661293868421047 : Nat.Prime 447661293868421047 := by
  refine fastPratt 447661293868421047 3 59 [2, 3, 3, 61, 439, 5881, 157917953] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime439 | exact ecPrime5881 | exact ecPrime157917953

private theorem ecPrime284712582900315785893 : Nat.Prime 284712582900315785893 := by
  refine fastPratt 284712582900315785893 6 68 [2, 2, 3, 53, 447661293868421047] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime53 | exact ecPrime447661293868421047

public theorem primeLeaf : Nat.Prime 284712582900315785893 := ecPrime284712582900315785893

end TailCertificate.DNew.P1122F2

public theorem TailCertificate.DNew.prime_284712582900315785893 : Nat.Prime 284712582900315785893 := TailCertificate.DNew.P1122F2.primeLeaf

#print axioms TailCertificate.DNew.prime_284712582900315785893


namespace TailCertificate.DNew.P1122F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime14327 : Nat.Prime 14327 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime212987 : Nat.Prime 212987 := by norm_num

private theorem ecPrime2981819 : Nat.Prime 2981819 := by
  refine fastPratt 2981819 2 22 [2, 7, 212987] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime212987

private theorem ecPrime1368253720766441128986571019 : Nat.Prime 1368253720766441128986571019 := by
  refine blsCheck 1368253720766441128986571019 145973251275866674810647115 939851457886 929061507235 1548 929061507234 40 [2, 11, 14327, 2981819] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime14327 | exact ecPrime2981819

public theorem primeLeaf : Nat.Prime 1368253720766441128986571019 := ecPrime1368253720766441128986571019

end TailCertificate.DNew.P1122F3

public theorem TailCertificate.DNew.prime_1368253720766441128986571019 : Nat.Prime 1368253720766441128986571019 := TailCertificate.DNew.P1122F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1368253720766441128986571019


namespace TailCertificate.DNew.P1122F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime8461 : Nat.Prime 8461 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime6464611 : Nat.Prime 6464611 := by
  refine fastPratt 6464611 2 23 [2, 3, 3, 3, 3, 5, 23, 347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime347

private theorem ecPrime38787667 : Nat.Prime 38787667 := by
  refine fastPratt 38787667 2 26 [2, 3, 6464611] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime6464611

private theorem ecPrime698178007 : Nat.Prime 698178007 := by
  refine fastPratt 698178007 3 30 [2, 3, 3, 38787667] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime38787667

private theorem ecPrime157788229583 : Nat.Prime 157788229583 := by
  refine fastPratt 157788229583 5 38 [2, 113, 698178007] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime113 | exact ecPrime698178007

private theorem ecPrime65223765052767448107667772466254205907015099 : Nat.Prime 65223765052767448107667772466254205907015099 := by
  refine blsCheck 65223765052767448107667772466254205907015099 17450518720674561535962581832028238275315914 953222994298258782 218858304669239773 71782213 218858304669239772 60 [2, 3, 7, 17, 8461, 157788229583] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime8461 | exact ecPrime157788229583

public theorem primeLeaf : Nat.Prime 65223765052767448107667772466254205907015099 := ecPrime65223765052767448107667772466254205907015099

end TailCertificate.DNew.P1122F4

public theorem TailCertificate.DNew.prime_65223765052767448107667772466254205907015099 : Nat.Prime 65223765052767448107667772466254205907015099 := TailCertificate.DNew.P1122F4.primeLeaf

#print axioms TailCertificate.DNew.prime_65223765052767448107667772466254205907015099

