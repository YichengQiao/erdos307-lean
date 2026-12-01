module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2524F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime1237 : Nat.Prime 1237 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime107754217 : Nat.Prime 107754217 := by
  refine fastPratt 107754217 5 27 [2, 2, 2, 3, 43, 193, 541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime193 | exact ecPrime541

private theorem ecPrime431016869 : Nat.Prime 431016869 := by
  refine fastPratt 431016869 2 29 [2, 2, 107754217] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime107754217

private theorem ecPrime5962949424002353 : Nat.Prime 5962949424002353 := by
  refine fastPratt 5962949424002353 5 53 [2, 2, 2, 2, 3, 233, 1237, 431016869] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime233 | exact ecPrime1237 | exact ecPrime431016869

private theorem ecPrime679776234336268243 : Nat.Prime 679776234336268243 := by
  refine fastPratt 679776234336268243 2 60 [2, 3, 19, 5962949424002353] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime5962949424002353

public theorem primeLeaf : Nat.Prime 679776234336268243 := ecPrime679776234336268243

end TailCertificate.DNew.P2524F0

public theorem TailCertificate.DNew.prime_679776234336268243 : Nat.Prime 679776234336268243 := TailCertificate.DNew.P2524F0.primeLeaf

#print axioms TailCertificate.DNew.prime_679776234336268243


namespace TailCertificate.DNew.P2524F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime22783 : Nat.Prime 22783 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime18797 : Nat.Prime 18797 := by norm_num

private theorem ecPrime6917297 : Nat.Prime 6917297 := by
  refine fastPratt 6917297 3 23 [2, 2, 2, 2, 23, 18797] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime18797

private theorem ecPrime1009925363 : Nat.Prime 1009925363 := by
  refine fastPratt 1009925363 2 30 [2, 73, 6917297] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime73 | exact ecPrime6917297

private theorem ecPrime30297760891 : Nat.Prime 30297760891 := by
  refine fastPratt 30297760891 2 35 [2, 3, 5, 1009925363] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1009925363

private theorem ecPrime85593961911076973 : Nat.Prime 85593961911076973 := by
  refine fastPratt 85593961911076973 2 57 [2, 2, 31, 22783, 30297760891] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime22783 | exact ecPrime30297760891

private theorem ecPrime1198315466755077623 : Nat.Prime 1198315466755077623 := by
  refine fastPratt 1198315466755077623 7 61 [2, 7, 85593961911076973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime85593961911076973

private theorem ecPrime3106033689829161198817 : Nat.Prime 3106033689829161198817 := by
  refine fastPratt 3106033689829161198817 5 72 [2, 2, 2, 2, 2, 3, 3, 3, 3, 1198315466755077623] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1198315466755077623

public theorem primeLeaf : Nat.Prime 3106033689829161198817 := ecPrime3106033689829161198817

end TailCertificate.DNew.P2524F1

public theorem TailCertificate.DNew.prime_3106033689829161198817 : Nat.Prime 3106033689829161198817 := TailCertificate.DNew.P2524F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3106033689829161198817


namespace TailCertificate.DNew.P2524F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime389 : Nat.Prime 389 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime5861 : Nat.Prime 5861 := by norm_num

private theorem ecPrime2649173 : Nat.Prime 2649173 := by
  refine fastPratt 2649173 2 22 [2, 2, 113, 5861] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime113 | exact ecPrime5861

private theorem ecPrime173774419777709051304193 : Nat.Prime 173774419777709051304193 := by
  refine partialOrder 173774419777709051304193 51559985092323037183513 105262282368768 47 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 19, 389, 2649173] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime389 | exact ecPrime2649173

public theorem primeLeaf : Nat.Prime 173774419777709051304193 := ecPrime173774419777709051304193

end TailCertificate.DNew.P2524F2

public theorem TailCertificate.DNew.prime_173774419777709051304193 : Nat.Prime 173774419777709051304193 := TailCertificate.DNew.P2524F2.primeLeaf

#print axioms TailCertificate.DNew.prime_173774419777709051304193


namespace TailCertificate.DNew.P2524F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5639 : Nat.Prime 5639 := by norm_num

private theorem ecPrime63737 : Nat.Prime 63737 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime1447 : Nat.Prime 1447 := by norm_num

private theorem ecPrime186972659 : Nat.Prime 186972659 := by
  refine fastPratt 186972659 2 28 [2, 23, 53, 53, 1447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime53 | exact ecPrime1447

private theorem ecPrime1466345567280036429696389058721787227586640040102103 : Nat.Prime 1466345567280036429696389058721787227586640040102103 := by
  refine blsCheck 1466345567280036429696389058721787227586640040102103 1290139005241481024647118092872839490343855244968156 134400787263450874 86300309058228343 81176945421865320 86300309058228341 57 [2, 5639, 63737, 186972659] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5639 | exact ecPrime63737 | exact ecPrime186972659

public theorem primeLeaf : Nat.Prime 1466345567280036429696389058721787227586640040102103 := ecPrime1466345567280036429696389058721787227586640040102103

end TailCertificate.DNew.P2524F3

public theorem TailCertificate.DNew.prime_1466345567280036429696389058721787227586640040102103 : Nat.Prime 1466345567280036429696389058721787227586640040102103 := TailCertificate.DNew.P2524F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1466345567280036429696389058721787227586640040102103

