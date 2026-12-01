module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3258F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime4567 : Nat.Prime 4567 := by norm_num

public theorem primeLeaf : Nat.Prime 4567 := ecPrime4567

end TailCertificate.DNew.P3258F0

public theorem TailCertificate.DNew.prime_4567 : Nat.Prime 4567 := TailCertificate.DNew.P3258F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4567


namespace TailCertificate.DNew.P3258F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime619 : Nat.Prime 619 := by norm_num

private theorem ecPrime1567 : Nat.Prime 1567 := by norm_num

private theorem ecPrime2357 : Nat.Prime 2357 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime2173879 : Nat.Prime 2173879 := by
  refine fastPratt 2173879 3 22 [2, 3, 3, 3, 3, 3, 3, 3, 7, 71] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime71

private theorem ecPrime59639753705091829 : Nat.Prime 59639753705091829 := by
  refine fastPratt 59639753705091829 2 56 [2, 2, 3, 619, 1567, 2357, 2173879] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime619 | exact ecPrime1567 | exact ecPrime2357 | exact ecPrime2173879

public theorem primeLeaf : Nat.Prime 59639753705091829 := ecPrime59639753705091829

end TailCertificate.DNew.P3258F1

public theorem TailCertificate.DNew.prime_59639753705091829 : Nat.Prime 59639753705091829 := TailCertificate.DNew.P3258F1.primeLeaf

#print axioms TailCertificate.DNew.prime_59639753705091829


namespace TailCertificate.DNew.P3258F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime3083 : Nat.Prime 3083 := by norm_num

private theorem ecPrime14851 : Nat.Prime 14851 := by norm_num

private theorem ecPrime167850130579 : Nat.Prime 167850130579 := by
  refine fastPratt 167850130579 2 38 [2, 3, 13, 47, 3083, 14851] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime47 | exact ecPrime3083 | exact ecPrime14851

private theorem ecPrime99588839475132281 : Nat.Prime 99588839475132281 := by
  refine fastPratt 99588839475132281 11 57 [2, 2, 2, 5, 7, 13, 163, 167850130579] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime13 | exact ecPrime163 | exact ecPrime167850130579

public theorem primeLeaf : Nat.Prime 99588839475132281 := ecPrime99588839475132281

end TailCertificate.DNew.P3258F2

public theorem TailCertificate.DNew.prime_99588839475132281 : Nat.Prime 99588839475132281 := TailCertificate.DNew.P3258F2.primeLeaf

#print axioms TailCertificate.DNew.prime_99588839475132281


namespace TailCertificate.DNew.P3258F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime190837 : Nat.Prime 190837 := by norm_num

private theorem ecPrime68473 : Nat.Prime 68473 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime1848031 : Nat.Prime 1848031 := by
  refine fastPratt 1848031 6 21 [2, 3, 5, 229, 269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime229 | exact ecPrime269

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime3917 : Nat.Prime 3917 := by norm_num

private theorem ecPrime196699 : Nat.Prime 196699 := by norm_num

private theorem ecPrime218813475173 : Nat.Prime 218813475173 := by
  refine fastPratt 218813475173 2 38 [2, 2, 71, 3917, 196699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime71 | exact ecPrime3917 | exact ecPrime196699

private theorem ecPrime703654989776998203152431017998285574887180742642176089490279 : Nat.Prime 703654989776998203152431017998285574887180742642176089490279 := by
  refine blsCheck 703654989776998203152431017998285574887180742642176089490279 378697595989158039929735482712394591530187711758771094114611 55377413490620286275398 1680553117878680899697 229453368131168 1680553117878680899696 76 [2, 68473, 1848031, 218813475173] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime68473 | exact ecPrime1848031 | exact ecPrime218813475173

private theorem ecPrime8325571251612526377890029647267807103794184505783507420183495158427 : Nat.Prime 8325571251612526377890029647267807103794184505783507420183495158427 := by
  refine fastPratt 8325571251612526377890029647267807103794184505783507420183495158427 2 223 [2, 31, 190837, 703654989776998203152431017998285574887180742642176089490279] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime190837 | exact ecPrime703654989776998203152431017998285574887180742642176089490279

public theorem primeLeaf : Nat.Prime 8325571251612526377890029647267807103794184505783507420183495158427 := ecPrime8325571251612526377890029647267807103794184505783507420183495158427

end TailCertificate.DNew.P3258F3

public theorem TailCertificate.DNew.prime_8325571251612526377890029647267807103794184505783507420183495158427 : Nat.Prime 8325571251612526377890029647267807103794184505783507420183495158427 := TailCertificate.DNew.P3258F3.primeLeaf

#print axioms TailCertificate.DNew.prime_8325571251612526377890029647267807103794184505783507420183495158427

