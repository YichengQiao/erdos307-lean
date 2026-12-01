module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1929F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime839 : Nat.Prime 839 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime32303 : Nat.Prime 32303 := by norm_num

private theorem ecPrime1615151 : Nat.Prime 1615151 := by
  refine fastPratt 1615151 13 21 [2, 5, 5, 32303] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime32303

private theorem ecPrime540020101246706038741137077 : Nat.Prime 540020101246706038741137077 := by
  refine blsCheck 540020101246706038741137077 434900639720175838829813863 5420446756 4297337685 18379756 4297337684 33 [2, 2, 839, 1615151] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime839 | exact ecPrime1615151

public theorem primeLeaf : Nat.Prime 540020101246706038741137077 := ecPrime540020101246706038741137077

end TailCertificate.DNew.P1929F0

public theorem TailCertificate.DNew.prime_540020101246706038741137077 : Nat.Prime 540020101246706038741137077 := TailCertificate.DNew.P1929F0.primeLeaf

#print axioms TailCertificate.DNew.prime_540020101246706038741137077


namespace TailCertificate.DNew.P1929F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime379 : Nat.Prime 379 := by norm_num

private theorem ecPrime1583 : Nat.Prime 1583 := by norm_num

private theorem ecPrime1360702477 : Nat.Prime 1360702477 := by
  refine fastPratt 1360702477 2 31 [2, 2, 3, 3, 3, 3, 7, 379, 1583] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime379 | exact ecPrime1583

private theorem ecPrime81931 : Nat.Prime 81931 := by norm_num

private theorem ecPrime1627 : Nat.Prime 1627 := by norm_num

private theorem ecPrime262351 : Nat.Prime 262351 := by norm_num

private theorem ecPrime17073803081 : Nat.Prime 17073803081 := by
  refine fastPratt 17073803081 3 34 [2, 2, 2, 5, 1627, 262351] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1627 | exact ecPrime262351

private theorem ecPrime2797747520458823 : Nat.Prime 2797747520458823 := by
  refine fastPratt 2797747520458823 5 52 [2, 81931, 17073803081] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime81931 | exact ecPrime17073803081

private theorem ecPrime29263393726316694766164980159105560454099677788181876351393425509866884813072943021 : Nat.Prime 29263393726316694766164980159105560454099677788181876351393425509866884813072943021 := by
  refine blsCheck 29263393726316694766164980159105560454099677788181876351393425509866884813072943021 25218167073576231860588403321241266522204245283660477732860720128631881877959299051 20785684816854750334020957660 19252387889359071282243805337 67732329964335257303015811 19252387889359071282243805336 95 [2, 2, 3, 5, 7, 13, 1360702477, 2797747520458823] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime13 | exact ecPrime1360702477 | exact ecPrime2797747520458823

public theorem primeLeaf : Nat.Prime 29263393726316694766164980159105560454099677788181876351393425509866884813072943021 := ecPrime29263393726316694766164980159105560454099677788181876351393425509866884813072943021

end TailCertificate.DNew.P1929F1

public theorem TailCertificate.DNew.prime_29263393726316694766164980159105560454099677788181876351393425509866884813072943021 : Nat.Prime 29263393726316694766164980159105560454099677788181876351393425509866884813072943021 := TailCertificate.DNew.P1929F1.primeLeaf

#print axioms TailCertificate.DNew.prime_29263393726316694766164980159105560454099677788181876351393425509866884813072943021

