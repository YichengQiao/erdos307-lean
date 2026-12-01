module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3404F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime41149 : Nat.Prime 41149 := by norm_num

public theorem primeLeaf : Nat.Prime 41149 := ecPrime41149

end TailCertificate.DNew.P3404F0

public theorem TailCertificate.DNew.prime_41149 : Nat.Prime 41149 := TailCertificate.DNew.P3404F0.primeLeaf

#print axioms TailCertificate.DNew.prime_41149


namespace TailCertificate.DNew.P3404F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime419 : Nat.Prime 419 := by norm_num

private theorem ecPrime2473 : Nat.Prime 2473 := by norm_num

private theorem ecPrime14506619 : Nat.Prime 14506619 := by
  refine fastPratt 14506619 2 24 [2, 7, 419, 2473] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime419 | exact ecPrime2473

public theorem primeLeaf : Nat.Prime 14506619 := ecPrime14506619

end TailCertificate.DNew.P3404F1

public theorem TailCertificate.DNew.prime_14506619 : Nat.Prime 14506619 := TailCertificate.DNew.P3404F1.primeLeaf

#print axioms TailCertificate.DNew.prime_14506619


namespace TailCertificate.DNew.P3404F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime2707 : Nat.Prime 2707 := by norm_num

private theorem ecPrime4787 : Nat.Prime 4787 := by norm_num

private theorem ecPrime17491 : Nat.Prime 17491 := by norm_num

private theorem ecPrime34451640836489 : Nat.Prime 34451640836489 := by
  refine fastPratt 34451640836489 3 45 [2, 2, 2, 19, 2707, 4787, 17491] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime2707 | exact ecPrime4787 | exact ecPrime17491

public theorem primeLeaf : Nat.Prime 34451640836489 := ecPrime34451640836489

end TailCertificate.DNew.P3404F2

public theorem TailCertificate.DNew.prime_34451640836489 : Nat.Prime 34451640836489 := TailCertificate.DNew.P3404F2.primeLeaf

#print axioms TailCertificate.DNew.prime_34451640836489


namespace TailCertificate.DNew.P3404F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime147179 : Nat.Prime 147179 := by norm_num

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime22031 : Nat.Prime 22031 := by norm_num

private theorem ecPrime4517 : Nat.Prime 4517 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime9631 : Nat.Prime 9631 := by norm_num

private theorem ecPrime2985611 : Nat.Prime 2985611 := by
  refine fastPratt 2985611 2 22 [2, 5, 31, 9631] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime9631

private theorem ecPrime323664117289 : Nat.Prime 323664117289 := by
  refine fastPratt 323664117289 11 39 [2, 2, 2, 3, 4517, 2985611] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4517 | exact ecPrime2985611

private theorem ecPrime22480653516839530648039 : Nat.Prime 22480653516839530648039 := by
  refine fastPratt 22480653516839530648039 3 75 [2, 3, 3, 3, 3, 3, 13, 499, 22031, 323664117289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime499 | exact ecPrime22031 | exact ecPrime323664117289

private theorem ecPrime516154096216968343874646189037 : Nat.Prime 516154096216968343874646189037 := by
  refine fastPratt 516154096216968343874646189037 5 99 [2, 2, 3, 13, 147179, 22480653516839530648039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime147179 | exact ecPrime22480653516839530648039

public theorem primeLeaf : Nat.Prime 516154096216968343874646189037 := ecPrime516154096216968343874646189037

end TailCertificate.DNew.P3404F3

public theorem TailCertificate.DNew.prime_516154096216968343874646189037 : Nat.Prime 516154096216968343874646189037 := TailCertificate.DNew.P3404F3.primeLeaf

#print axioms TailCertificate.DNew.prime_516154096216968343874646189037


namespace TailCertificate.DNew.P3404F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime40361 : Nat.Prime 40361 := by norm_num

private theorem ecPrime158419 : Nat.Prime 158419 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime68473 : Nat.Prime 68473 := by norm_num

private theorem ecPrime159329072014036561705349 : Nat.Prime 159329072014036561705349 := by
  refine blsCheck 159329072014036561705349 63411218190263496849619 78607004 61342807 25785320 61342806 27 [2, 2, 7, 41, 68473] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime41 | exact ecPrime68473

private theorem ecPrime58107576461197046353023808508875533764082087941810125185779 : Nat.Prime 58107576461197046353023808508875533764082087941810125185779 := by
  refine partialOrder 58107576461197046353023808508875533764082087941810125185779 54858276393389109114387362948555094912998744836691599974743 2037484003882613422629648029772782 111 [2, 40361, 158419, 159329072014036561705349] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime40361 | exact ecPrime158419 | exact ecPrime159329072014036561705349

public theorem primeLeaf : Nat.Prime 58107576461197046353023808508875533764082087941810125185779 := ecPrime58107576461197046353023808508875533764082087941810125185779

end TailCertificate.DNew.P3404F4

public theorem TailCertificate.DNew.prime_58107576461197046353023808508875533764082087941810125185779 : Nat.Prime 58107576461197046353023808508875533764082087941810125185779 := TailCertificate.DNew.P3404F4.primeLeaf

#print axioms TailCertificate.DNew.prime_58107576461197046353023808508875533764082087941810125185779

