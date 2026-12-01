module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2081F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime2927 : Nat.Prime 2927 := by norm_num

private theorem ecPrime8167 : Nat.Prime 8167 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime5025791 : Nat.Prime 5025791 := by
  refine fastPratt 5025791 7 23 [2, 5, 7, 11, 61, 107] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime61 | exact ecPrime107

private theorem ecPrime176676565489537560859 : Nat.Prime 176676565489537560859 := by
  refine fastPratt 176676565489537560859 2 68 [2, 3, 3, 3, 113, 241, 2927, 8167, 5025791] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime113 | exact ecPrime241 | exact ecPrime2927 | exact ecPrime8167 | exact ecPrime5025791

public theorem primeLeaf : Nat.Prime 176676565489537560859 := ecPrime176676565489537560859

end TailCertificate.DNew.P2081F0

public theorem TailCertificate.DNew.prime_176676565489537560859 : Nat.Prime 176676565489537560859 := TailCertificate.DNew.P2081F0.primeLeaf

#print axioms TailCertificate.DNew.prime_176676565489537560859


namespace TailCertificate.DNew.P2081F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime419 : Nat.Prime 419 := by norm_num

private theorem ecPrime431 : Nat.Prime 431 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime379 : Nat.Prime 379 := by norm_num

private theorem ecPrime5427281 : Nat.Prime 5427281 := by
  refine fastPratt 5427281 3 23 [2, 2, 2, 2, 5, 179, 379] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime179 | exact ecPrime379

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime50785597 : Nat.Prime 50785597 := by
  refine fastPratt 50785597 2 26 [2, 2, 3, 3, 3, 17, 139, 199] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime139 | exact ecPrime199

private theorem ecPrime3859705373 : Nat.Prime 3859705373 := by
  refine fastPratt 3859705373 2 32 [2, 2, 19, 50785597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime50785597

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime15107 : Nat.Prime 15107 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime1429 : Nat.Prime 1429 := by norm_num

private theorem ecPrime633095587 : Nat.Prime 633095587 := by
  refine fastPratt 633095587 3 30 [2, 3, 3, 151, 163, 1429] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime151 | exact ecPrime163 | exact ecPrime1429

private theorem ecPrime5910660170275963 : Nat.Prime 5910660170275963 := by
  refine fastPratt 5910660170275963 2 53 [2, 3, 103, 15107, 633095587] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime103 | exact ecPrime15107 | exact ecPrime633095587

private theorem ecPrime212783766129934669 : Nat.Prime 212783766129934669 := by
  refine fastPratt 212783766129934669 2 58 [2, 2, 3, 3, 5910660170275963] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5910660170275963

private theorem ecPrime14945489236318018769884901209753501310838248358689451666913962962185265600728679280415077389 : Nat.Prime 14945489236318018769884901209753501310838248358689451666913962962185265600728679280415077389 := by
  refine blsCheck 14945489236318018769884901209753501310838248358689451666913962962185265600728679280415077389 12991065724890770391235184756902902597894140820815797978091463191910775659089084220682125501 1329769261999696675138692896774654605866116 531499226963443583418949538580719626673851 8451962 531499226963443583418949538580719626673850 140 [2, 2, 7, 59, 419, 431, 5427281, 3859705373, 212783766129934669] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime59 | exact ecPrime419 | exact ecPrime431 | exact ecPrime5427281 | exact ecPrime3859705373 | exact ecPrime212783766129934669

public theorem primeLeaf : Nat.Prime 14945489236318018769884901209753501310838248358689451666913962962185265600728679280415077389 := ecPrime14945489236318018769884901209753501310838248358689451666913962962185265600728679280415077389

end TailCertificate.DNew.P2081F1

public theorem TailCertificate.DNew.prime_14945489236318018769884901209753501310838248358689451666913962962185265600728679280415077389 : Nat.Prime 14945489236318018769884901209753501310838248358689451666913962962185265600728679280415077389 := TailCertificate.DNew.P2081F1.primeLeaf

#print axioms TailCertificate.DNew.prime_14945489236318018769884901209753501310838248358689451666913962962185265600728679280415077389

