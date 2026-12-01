module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2512F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime1933 : Nat.Prime 1933 := by norm_num

private theorem ecPrime362723 : Nat.Prime 362723 := by norm_num

private theorem ecPrime1402287119 : Nat.Prime 1402287119 := by
  refine fastPratt 1402287119 7 31 [2, 1933, 362723] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1933 | exact ecPrime362723

private theorem ecPrime2341819488731 : Nat.Prime 2341819488731 := by
  refine fastPratt 2341819488731 2 42 [2, 5, 167, 1402287119] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime167 | exact ecPrime1402287119

public theorem primeLeaf : Nat.Prime 2341819488731 := ecPrime2341819488731

end TailCertificate.DNew.P2512F0

public theorem TailCertificate.DNew.prime_2341819488731 : Nat.Prime 2341819488731 := TailCertificate.DNew.P2512F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2341819488731


namespace TailCertificate.DNew.P2512F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime2027 : Nat.Prime 2027 := by norm_num

private theorem ecPrime18097 : Nat.Prime 18097 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime563 : Nat.Prime 563 := by norm_num

private theorem ecPrime1696883 : Nat.Prime 1696883 := by
  refine fastPratt 1696883 2 21 [2, 11, 137, 563] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime137 | exact ecPrime563

private theorem ecPrime101812981 : Nat.Prime 101812981 := by
  refine fastPratt 101812981 6 27 [2, 2, 3, 5, 1696883] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1696883

private theorem ecPrime5266021175700906991 : Nat.Prime 5266021175700906991 := by
  refine fastPratt 5266021175700906991 3 63 [2, 3, 5, 47, 2027, 18097, 101812981] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime47 | exact ecPrime2027 | exact ecPrime18097 | exact ecPrime101812981

public theorem primeLeaf : Nat.Prime 5266021175700906991 := ecPrime5266021175700906991

end TailCertificate.DNew.P2512F1

public theorem TailCertificate.DNew.prime_5266021175700906991 : Nat.Prime 5266021175700906991 := TailCertificate.DNew.P2512F1.primeLeaf

#print axioms TailCertificate.DNew.prime_5266021175700906991


namespace TailCertificate.DNew.P2512F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime26893 : Nat.Prime 26893 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime79986971 : Nat.Prime 79986971 := by
  refine fastPratt 79986971 6 27 [2, 5, 7, 37, 89, 347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime37 | exact ecPrime89 | exact ecPrime347

private theorem ecPrime80147 : Nat.Prime 80147 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime773 : Nat.Prime 773 := by norm_num

private theorem ecPrime1038913 : Nat.Prime 1038913 := by
  refine fastPratt 1038913 5 20 [2, 2, 2, 2, 2, 2, 3, 7, 773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime773

private theorem ecPrime2664504326753 : Nat.Prime 2664504326753 := by
  refine fastPratt 2664504326753 3 42 [2, 2, 2, 2, 2, 80147, 1038913] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime80147 | exact ecPrime1038913

private theorem ecPrime712846910952539414126661125267042258994666142404313584568387528947519450651209 : Nat.Prime 712846910952539414126661125267042258994666142404313584568387528947519450651209 := by
  refine blsCheck 712846910952539414126661125267042258994666142404313584568387528947519450651209 421472072506444340133996606243635202393225823218091424859843532105365891364592 320968904256972810089359304 218824899188871203895097097 6919430518772252341444545 218824899188871203895097096 89 [2, 2, 2, 7, 26893, 79986971, 2664504326753] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime26893 | exact ecPrime79986971 | exact ecPrime2664504326753

public theorem primeLeaf : Nat.Prime 712846910952539414126661125267042258994666142404313584568387528947519450651209 := ecPrime712846910952539414126661125267042258994666142404313584568387528947519450651209

end TailCertificate.DNew.P2512F2

public theorem TailCertificate.DNew.prime_712846910952539414126661125267042258994666142404313584568387528947519450651209 : Nat.Prime 712846910952539414126661125267042258994666142404313584568387528947519450651209 := TailCertificate.DNew.P2512F2.primeLeaf

#print axioms TailCertificate.DNew.prime_712846910952539414126661125267042258994666142404313584568387528947519450651209

