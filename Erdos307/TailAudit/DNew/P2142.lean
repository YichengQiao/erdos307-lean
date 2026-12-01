module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2142F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime1873 : Nat.Prime 1873 := by norm_num

private theorem ecPrime1998116401 : Nat.Prime 1998116401 := by
  refine fastPratt 1998116401 11 31 [2, 2, 2, 2, 3, 5, 5, 7, 127, 1873] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime127 | exact ecPrime1873

public theorem primeLeaf : Nat.Prime 1998116401 := ecPrime1998116401

end TailCertificate.DNew.P2142F0

public theorem TailCertificate.DNew.prime_1998116401 : Nat.Prime 1998116401 := TailCertificate.DNew.P2142F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1998116401


namespace TailCertificate.DNew.P2142F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime76123 : Nat.Prime 76123 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime5113 : Nat.Prime 5113 := by norm_num

private theorem ecPrime6211 : Nat.Prime 6211 := by norm_num

private theorem ecPrime1333787407 : Nat.Prime 1333787407 := by
  refine fastPratt 1333787407 3 31 [2, 3, 7, 5113, 6211] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime5113 | exact ecPrime6211

private theorem ecPrime6623588263163 : Nat.Prime 6623588263163 := by
  refine fastPratt 6623588263163 2 43 [2, 13, 191, 1333787407] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime191 | exact ecPrime1333787407

private theorem ecPrime15126222280702711471 : Nat.Prime 15126222280702711471 := by
  refine fastPratt 15126222280702711471 3 64 [2, 3, 5, 76123, 6623588263163] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime76123 | exact ecPrime6623588263163

public theorem primeLeaf : Nat.Prime 15126222280702711471 := ecPrime15126222280702711471

end TailCertificate.DNew.P2142F1

public theorem TailCertificate.DNew.prime_15126222280702711471 : Nat.Prime 15126222280702711471 := TailCertificate.DNew.P2142F1.primeLeaf

#print axioms TailCertificate.DNew.prime_15126222280702711471


namespace TailCertificate.DNew.P2142F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime821 : Nat.Prime 821 := by norm_num

private theorem ecPrime2579 : Nat.Prime 2579 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime138739 : Nat.Prime 138739 := by norm_num

private theorem ecPrime12442113521 : Nat.Prime 12442113521 := by
  refine fastPratt 12442113521 3 34 [2, 2, 2, 2, 5, 19, 59, 138739] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime59 | exact ecPrime138739

private theorem ecPrime52688842085422079 : Nat.Prime 52688842085422079 := by
  refine fastPratt 52688842085422079 11 56 [2, 821, 2579, 12442113521] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime821 | exact ecPrime2579 | exact ecPrime12442113521

private theorem ecPrime278829352316053642069 : Nat.Prime 278829352316053642069 := by
  refine fastPratt 278829352316053642069 6 68 [2, 2, 3, 3, 3, 7, 7, 52688842085422079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime52688842085422079

public theorem primeLeaf : Nat.Prime 278829352316053642069 := ecPrime278829352316053642069

end TailCertificate.DNew.P2142F2

public theorem TailCertificate.DNew.prime_278829352316053642069 : Nat.Prime 278829352316053642069 := TailCertificate.DNew.P2142F2.primeLeaf

#print axioms TailCertificate.DNew.prime_278829352316053642069


namespace TailCertificate.DNew.P2142F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime373 : Nat.Prime 373 := by norm_num

private theorem ecPrime3457 : Nat.Prime 3457 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime702701 : Nat.Prime 702701 := by norm_num

private theorem ecPrime102594347 : Nat.Prime 102594347 := by
  refine fastPratt 102594347 2 27 [2, 73, 702701] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime73 | exact ecPrime702701

private theorem ecPrime8617925149 : Nat.Prime 8617925149 := by
  refine fastPratt 8617925149 22 34 [2, 2, 3, 7, 102594347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime102594347

private theorem ecPrime357506006881117 : Nat.Prime 357506006881117 := by
  refine fastPratt 357506006881117 2 49 [2, 2, 3, 3457, 8617925149] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3457 | exact ecPrime8617925149

private theorem ecPrime81811548104511941138935481686905048421748965049734643594984995531 : Nat.Prime 81811548104511941138935481686905048421748965049734643594984995531 := by
  refine blsCheck 81811548104511941138935481686905048421748965049734643594984995531 30568139267536935631642253010367507114843464802786821982724753992 199068493210122033384030 30608485814431041960781 2064474640192491009 30608485814431041960780 78 [2, 3, 3, 3, 3, 5, 19, 97, 373, 357506006881117] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19 | exact ecPrime97 | exact ecPrime373 | exact ecPrime357506006881117

public theorem primeLeaf : Nat.Prime 81811548104511941138935481686905048421748965049734643594984995531 := ecPrime81811548104511941138935481686905048421748965049734643594984995531

end TailCertificate.DNew.P2142F3

public theorem TailCertificate.DNew.prime_81811548104511941138935481686905048421748965049734643594984995531 : Nat.Prime 81811548104511941138935481686905048421748965049734643594984995531 := TailCertificate.DNew.P2142F3.primeLeaf

#print axioms TailCertificate.DNew.prime_81811548104511941138935481686905048421748965049734643594984995531

