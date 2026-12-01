module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1845F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime842801 : Nat.Prime 842801 := by norm_num

private theorem ecPrime170322784352437412263 : Nat.Prime 170322784352437412263 := by
  refine blsCheck 170322784352437412263 134522609190596702208 247783494 34101517 2774 34101516 28 [2, 3, 7, 7, 842801] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime842801

public theorem primeLeaf : Nat.Prime 170322784352437412263 := ecPrime170322784352437412263

end TailCertificate.DNew.P1845F0

public theorem TailCertificate.DNew.prime_170322784352437412263 : Nat.Prime 170322784352437412263 := TailCertificate.DNew.P1845F0.primeLeaf

#print axioms TailCertificate.DNew.prime_170322784352437412263


namespace TailCertificate.DNew.P1845F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1409 : Nat.Prime 1409 := by norm_num

private theorem ecPrime11777 : Nat.Prime 11777 := by norm_num

private theorem ecPrime199125517 : Nat.Prime 199125517 := by
  refine fastPratt 199125517 2 28 [2, 2, 3, 1409, 11777] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1409 | exact ecPrime11777

private theorem ecPrime16063 : Nat.Prime 16063 := by norm_num

private theorem ecPrime246271 : Nat.Prime 246271 := by norm_num

private theorem ecPrime63293617169 : Nat.Prime 63293617169 := by
  refine fastPratt 63293617169 3 36 [2, 2, 2, 2, 16063, 246271] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime16063 | exact ecPrime246271

private theorem ecPrime759523406029 : Nat.Prime 759523406029 := by
  refine fastPratt 759523406029 2 40 [2, 2, 3, 63293617169] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime63293617169

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime929 : Nat.Prime 929 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime9209 : Nat.Prime 9209 := by norm_num

private theorem ecPrime18970541 : Nat.Prime 18970541 := by
  refine fastPratt 18970541 3 25 [2, 2, 5, 103, 9209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime103 | exact ecPrime9209

private theorem ecPrime70494530357 : Nat.Prime 70494530357 := by
  refine fastPratt 70494530357 2 37 [2, 2, 929, 18970541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime929 | exact ecPrime18970541

private theorem ecPrime1409890607141 : Nat.Prime 1409890607141 := by
  refine fastPratt 1409890607141 2 41 [2, 2, 5, 70494530357] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime70494530357

private theorem ecPrime41493650010672633594164465941267674462834576571069580206550046236765121961785473083937 : Nat.Prime 41493650010672633594164465941267674462834576571069580206550046236765121961785473083937 := by
  refine blsCheck 41493650010672633594164465941267674462834576571069580206550046236765121961785473083937 2873082501706832063245870930468924891212420599135585652604352699610537844793429051304 6823441521218271852367726757504416 2121990948408448657328968821543829 891199002422553537 2121990948408448657328968821543828 113 [2, 2, 2, 2, 2, 199125517, 759523406029, 1409890607141] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime199125517 | exact ecPrime759523406029 | exact ecPrime1409890607141

public theorem primeLeaf : Nat.Prime 41493650010672633594164465941267674462834576571069580206550046236765121961785473083937 := ecPrime41493650010672633594164465941267674462834576571069580206550046236765121961785473083937

end TailCertificate.DNew.P1845F1

public theorem TailCertificate.DNew.prime_41493650010672633594164465941267674462834576571069580206550046236765121961785473083937 : Nat.Prime 41493650010672633594164465941267674462834576571069580206550046236765121961785473083937 := TailCertificate.DNew.P1845F1.primeLeaf

#print axioms TailCertificate.DNew.prime_41493650010672633594164465941267674462834576571069580206550046236765121961785473083937

