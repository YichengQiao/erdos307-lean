module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0023F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime40111 : Nat.Prime 40111 := by norm_num

private theorem ecPrime6658427 : Nat.Prime 6658427 := by
  refine fastPratt 6658427 2 23 [2, 83, 40111] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime83 | exact ecPrime40111

public theorem primeLeaf : Nat.Prime 6658427 := ecPrime6658427

end TailCertificate.DNew.P0023F0

public theorem TailCertificate.DNew.prime_6658427 : Nat.Prime 6658427 := TailCertificate.DNew.P0023F0.primeLeaf

#print axioms TailCertificate.DNew.prime_6658427


namespace TailCertificate.DNew.P0023F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime661 : Nat.Prime 661 := by norm_num

private theorem ecPrime739 : Nat.Prime 739 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime257069 : Nat.Prime 257069 := by norm_num

private theorem ecPrime4627243 : Nat.Prime 4627243 := by
  refine fastPratt 4627243 5 23 [2, 3, 3, 257069] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime257069

private theorem ecPrime9041244133589 : Nat.Prime 9041244133589 := by
  refine fastPratt 9041244133589 2 44 [2, 2, 661, 739, 4627243] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime661 | exact ecPrime739 | exact ecPrime4627243

public theorem primeLeaf : Nat.Prime 9041244133589 := ecPrime9041244133589

end TailCertificate.DNew.P0023F1

public theorem TailCertificate.DNew.prime_9041244133589 : Nat.Prime 9041244133589 := TailCertificate.DNew.P0023F1.primeLeaf

#print axioms TailCertificate.DNew.prime_9041244133589


namespace TailCertificate.DNew.P0023F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime1154539 : Nat.Prime 1154539 := by
  refine fastPratt 1154539 2 21 [2, 3, 3, 7, 7, 7, 11, 17] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime17

private theorem ecPrime15101 : Nat.Prime 15101 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime100633751 : Nat.Prime 100633751 := by
  refine fastPratt 100633751 7 27 [2, 5, 5, 5, 5, 7, 7, 31, 53] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime31 | exact ecPrime53

private theorem ecPrime2974584520554829722389173 : Nat.Prime 2974584520554829722389173 := by
  refine partialOrder 2974584520554829722389173 633637282218139501873604 18236043286212 45 [2, 2, 3, 15101, 100633751] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime15101 | exact ecPrime100633751

private theorem ecPrime1991878825910574480657334575623261 : Nat.Prime 1991878825910574480657334575623261 := by
  refine fastPratt 1991878825910574480657334575623261 2 111 [2, 2, 5, 29, 1154539, 2974584520554829722389173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29 | exact ecPrime1154539 | exact ecPrime2974584520554829722389173

public theorem primeLeaf : Nat.Prime 1991878825910574480657334575623261 := ecPrime1991878825910574480657334575623261

end TailCertificate.DNew.P0023F2

public theorem TailCertificate.DNew.prime_1991878825910574480657334575623261 : Nat.Prime 1991878825910574480657334575623261 := TailCertificate.DNew.P0023F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1991878825910574480657334575623261


namespace TailCertificate.DNew.P0023F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime1753 : Nat.Prime 1753 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime65831 : Nat.Prime 65831 := by norm_num

private theorem ecPrime107436193 : Nat.Prime 107436193 := by
  refine fastPratt 107436193 5 27 [2, 2, 2, 2, 2, 3, 17, 65831] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime65831

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime877 : Nat.Prime 877 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime6232441 : Nat.Prime 6232441 := by
  refine fastPratt 6232441 11 23 [2, 2, 2, 3, 5, 167, 311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime167 | exact ecPrime311

private theorem ecPrime74789293 : Nat.Prime 74789293 := by
  refine fastPratt 74789293 2 27 [2, 2, 3, 6232441] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime6232441

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime7451 : Nat.Prime 7451 := by norm_num

private theorem ecPrime9880027 : Nat.Prime 9880027 := by
  refine fastPratt 9880027 14 24 [2, 3, 13, 17, 7451] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime17 | exact ecPrime7451

private theorem ecPrime39520109 : Nat.Prime 39520109 := by
  refine fastPratt 39520109 2 26 [2, 2, 9880027] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime9880027

private theorem ecPrime818382417173 : Nat.Prime 818382417173 := by
  refine fastPratt 818382417173 2 40 [2, 2, 31, 167, 39520109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime167 | exact ecPrime39520109

private theorem ecPrime27074652642588878148705477950431 : Nat.Prime 27074652642588878148705477950431 := by
  refine blsCheck 27074652642588878148705477950431 16761106442718901760363284836779 73654417545570 54799903078499 4990 54799903078498 47 [2, 3, 3, 5, 818382417173] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime818382417173

private theorem ecPrime3111257929337856110676569313017583421256470633 : Nat.Prime 3111257929337856110676569313017583421256470633 := by
  refine fastPratt 3111257929337856110676569313017583421256470633 5 152 [2, 2, 2, 3, 73, 877, 74789293, 27074652642588878148705477950431] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime73 | exact ecPrime877 | exact ecPrime74789293 | exact ecPrime27074652642588878148705477950431

private theorem ecPrime5588893853046364456290237476797228121653510976434595769179267 : Nat.Prime 5588893853046364456290237476797228121653510976434595769179267 := by
  refine fastPratt 5588893853046364456290237476797228121653510976434595769179267 2 202 [2, 19, 251, 1753, 107436193, 3111257929337856110676569313017583421256470633] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime251 | exact ecPrime1753 | exact ecPrime107436193 | exact ecPrime3111257929337856110676569313017583421256470633

public theorem primeLeaf : Nat.Prime 5588893853046364456290237476797228121653510976434595769179267 := ecPrime5588893853046364456290237476797228121653510976434595769179267

end TailCertificate.DNew.P0023F3

public theorem TailCertificate.DNew.prime_5588893853046364456290237476797228121653510976434595769179267 : Nat.Prime 5588893853046364456290237476797228121653510976434595769179267 := TailCertificate.DNew.P0023F3.primeLeaf

#print axioms TailCertificate.DNew.prime_5588893853046364456290237476797228121653510976434595769179267

