module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0867F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime13807 : Nat.Prime 13807 := by norm_num

private theorem ecPrime2623331 : Nat.Prime 2623331 := by
  refine fastPratt 2623331 2 22 [2, 5, 19, 13807] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime13807

private theorem ecPrime5246663 : Nat.Prime 5246663 := by
  refine fastPratt 5246663 5 23 [2, 2623331] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2623331

public theorem primeLeaf : Nat.Prime 5246663 := ecPrime5246663

end TailCertificate.DNew.P0867F0

public theorem TailCertificate.DNew.prime_5246663 : Nat.Prime 5246663 := TailCertificate.DNew.P0867F0.primeLeaf

#print axioms TailCertificate.DNew.prime_5246663


namespace TailCertificate.DNew.P0867F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime15359 : Nat.Prime 15359 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime97259 : Nat.Prime 97259 := by norm_num

private theorem ecPrime11671081 : Nat.Prime 11671081 := by
  refine fastPratt 11671081 13 24 [2, 2, 2, 3, 5, 97259] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime97259

private theorem ecPrime245743816639873151101 : Nat.Prime 245743816639873151101 := by
  refine blsCheck 245743816639873151101 157457843843479125841 3501324300 159476677 20 159476676 32 [2, 2, 3, 5, 5, 11671081] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11671081

private theorem ecPrime10462579363527462109351437949 : Nat.Prime 10462579363527462109351437949 := by
  refine fastPratt 10462579363527462109351437949 18 94 [2, 2, 3, 3, 7, 11, 15359, 245743816639873151101] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime15359 | exact ecPrime245743816639873151101

public theorem primeLeaf : Nat.Prime 10462579363527462109351437949 := ecPrime10462579363527462109351437949

end TailCertificate.DNew.P0867F1

public theorem TailCertificate.DNew.prime_10462579363527462109351437949 : Nat.Prime 10462579363527462109351437949 := TailCertificate.DNew.P0867F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10462579363527462109351437949


namespace TailCertificate.DNew.P0867F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime1697077 : Nat.Prime 1697077 := by
  refine fastPratt 1697077 2 21 [2, 2, 3, 3, 17, 47, 59] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime47 | exact ecPrime59

private theorem ecPrime45293 : Nat.Prime 45293 := by norm_num

private theorem ecPrime3001 : Nat.Prime 3001 := by norm_num

private theorem ecPrime6530177 : Nat.Prime 6530177 := by
  refine fastPratt 6530177 3 23 [2, 2, 2, 2, 2, 2, 2, 17, 3001] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime3001

private theorem ecPrime227152363669249 : Nat.Prime 227152363669249 := by
  refine fastPratt 227152363669249 11 48 [2, 2, 2, 2, 2, 2, 2, 2, 3, 45293, 6530177] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime45293 | exact ecPrime6530177

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime11491 : Nat.Prime 11491 := by norm_num

private theorem ecPrime87458817558450353630033 : Nat.Prime 87458817558450353630033 := by
  refine blsCheck 87458817558450353630033 57751725034052128561905 8459766128 373282803 1222 373282802 33 [2, 2, 2, 2, 11, 47, 89, 11491] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime47 | exact ecPrime89 | exact ecPrime11491

private theorem ecPrime728992312511628228208508315932551050622955513941441185206994961838875240191 : Nat.Prime 728992312511628228208508315932551050622955513941441185206994961838875240191 := by
  refine partialOrder 728992312511628228208508315932551050622955513941441185206994961838875240191 420516613252637237677985907121532123446937476867415957798527478627116820198 390756170964455985707892347156207063053440217310 159 [2, 5, 19, 61, 1697077, 227152363669249, 87458817558450353630033] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime61 | exact ecPrime1697077 | exact ecPrime227152363669249 | exact ecPrime87458817558450353630033

public theorem primeLeaf : Nat.Prime 728992312511628228208508315932551050622955513941441185206994961838875240191 := ecPrime728992312511628228208508315932551050622955513941441185206994961838875240191

end TailCertificate.DNew.P0867F2

public theorem TailCertificate.DNew.prime_728992312511628228208508315932551050622955513941441185206994961838875240191 : Nat.Prime 728992312511628228208508315932551050622955513941441185206994961838875240191 := TailCertificate.DNew.P0867F2.primeLeaf

#print axioms TailCertificate.DNew.prime_728992312511628228208508315932551050622955513941441185206994961838875240191

