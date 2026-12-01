module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0224F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime6263 : Nat.Prime 6263 := by norm_num

public theorem primeLeaf : Nat.Prime 6263 := ecPrime6263

end TailCertificate.DNew.P0224F0

public theorem TailCertificate.DNew.prime_6263 : Nat.Prime 6263 := TailCertificate.DNew.P0224F0.primeLeaf

#print axioms TailCertificate.DNew.prime_6263


namespace TailCertificate.DNew.P0224F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime112939 : Nat.Prime 112939 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime2729 : Nat.Prime 2729 := by norm_num

private theorem ecPrime2903657 : Nat.Prime 2903657 := by
  refine fastPratt 2903657 5 22 [2, 2, 2, 7, 19, 2729] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19 | exact ecPrime2729

private theorem ecPrime226960556462506739520193028048749 : Nat.Prime 226960556462506739520193028048749 := by
  refine blsCheck 226960556462506739520193028048749 183169322264797367651976558219463 1074318722315748 693514775340643 196 693514775340642 50 [2, 2, 3, 3, 7, 13, 112939, 2903657] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime112939 | exact ecPrime2903657

public theorem primeLeaf : Nat.Prime 226960556462506739520193028048749 := ecPrime226960556462506739520193028048749

end TailCertificate.DNew.P0224F1

public theorem TailCertificate.DNew.prime_226960556462506739520193028048749 : Nat.Prime 226960556462506739520193028048749 := TailCertificate.DNew.P0224F1.primeLeaf

#print axioms TailCertificate.DNew.prime_226960556462506739520193028048749


namespace TailCertificate.DNew.P0224F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime337 : Nat.Prime 337 := by norm_num

private theorem ecPrime9281 : Nat.Prime 9281 := by norm_num

private theorem ecPrime3140207789 : Nat.Prime 3140207789 := by
  refine fastPratt 3140207789 2 32 [2, 2, 251, 337, 9281] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime251 | exact ecPrime337 | exact ecPrime9281

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime2963381 : Nat.Prime 2963381 := by
  refine fastPratt 2963381 2 22 [2, 2, 5, 7, 61, 347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime61 | exact ecPrime347

private theorem ecPrime4533972931 : Nat.Prime 4533972931 := by
  refine fastPratt 4533972931 2 33 [2, 3, 3, 5, 17, 2963381] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime2963381

private theorem ecPrime616620318617 : Nat.Prime 616620318617 := by
  refine fastPratt 616620318617 3 40 [2, 2, 2, 17, 4533972931] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime4533972931

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime859 : Nat.Prime 859 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime521 : Nat.Prime 521 := by norm_num

private theorem ecPrime45599 : Nat.Prime 45599 := by norm_num

private theorem ecPrime67033306705507 : Nat.Prime 67033306705507 := by
  refine fastPratt 67033306705507 2 46 [2, 3, 19, 53, 467, 521, 45599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime53 | exact ecPrime467 | exact ecPrime521 | exact ecPrime45599

private theorem ecPrime9296501043689958855644080374083840031683900156214362797 : Nat.Prime 9296501043689958855644080374083840031683900156214362797 := by
  refine blsCheck 9296501043689958855644080374083840031683900156214362797 6163313452281919328504039212480263098633976714278469493 22802317742172083148 16241919623780446421 17879753873431047 16241919623780446420 65 [2, 2, 3, 3, 11, 859, 67033306705507] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime859 | exact ecPrime67033306705507

private theorem ecPrime504026965113604447204699549209570138906266364152634483271834393284222434522909 : Nat.Prime 504026965113604447204699549209570138906266364152634483271834393284222434522909 := by
  refine fastPratt 504026965113604447204699549209570138906266364152634483271834393284222434522909 3 259 [2, 2, 7, 3140207789, 616620318617, 9296501043689958855644080374083840031683900156214362797] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime3140207789 | exact ecPrime616620318617 | exact ecPrime9296501043689958855644080374083840031683900156214362797

public theorem primeLeaf : Nat.Prime 504026965113604447204699549209570138906266364152634483271834393284222434522909 := ecPrime504026965113604447204699549209570138906266364152634483271834393284222434522909

end TailCertificate.DNew.P0224F2

public theorem TailCertificate.DNew.prime_504026965113604447204699549209570138906266364152634483271834393284222434522909 : Nat.Prime 504026965113604447204699549209570138906266364152634483271834393284222434522909 := TailCertificate.DNew.P0224F2.primeLeaf

#print axioms TailCertificate.DNew.prime_504026965113604447204699549209570138906266364152634483271834393284222434522909

