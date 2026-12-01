module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1558F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime2111 : Nat.Prime 2111 := by norm_num

private theorem ecPrime95961839 : Nat.Prime 95961839 := by
  refine fastPratt 95961839 7 27 [2, 7, 17, 191, 2111] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime191 | exact ecPrime2111

public theorem primeLeaf : Nat.Prime 95961839 := ecPrime95961839

end TailCertificate.DNew.P1558F0

public theorem TailCertificate.DNew.prime_95961839 : Nat.Prime 95961839 := TailCertificate.DNew.P1558F0.primeLeaf

#print axioms TailCertificate.DNew.prime_95961839


namespace TailCertificate.DNew.P1558F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime379 : Nat.Prime 379 := by norm_num

private theorem ecPrime31219 : Nat.Prime 31219 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime17351 : Nat.Prime 17351 := by norm_num

private theorem ecPrime66107311 : Nat.Prime 66107311 := by
  refine fastPratt 66107311 3 26 [2, 3, 5, 127, 17351] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime127 | exact ecPrime17351

private theorem ecPrime1868294345669314756649 : Nat.Prime 1868294345669314756649 := by
  refine fastPratt 1868294345669314756649 3 71 [2, 2, 2, 7, 13, 17, 193, 379, 31219, 66107311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime17 | exact ecPrime193 | exact ecPrime379 | exact ecPrime31219 | exact ecPrime66107311

public theorem primeLeaf : Nat.Prime 1868294345669314756649 := ecPrime1868294345669314756649

end TailCertificate.DNew.P1558F1

public theorem TailCertificate.DNew.prime_1868294345669314756649 : Nat.Prime 1868294345669314756649 := TailCertificate.DNew.P1558F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1868294345669314756649


namespace TailCertificate.DNew.P1558F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime613441 : Nat.Prime 613441 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime337 : Nat.Prime 337 := by norm_num

private theorem ecPrime18503 : Nat.Prime 18503 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime1871 : Nat.Prime 1871 := by norm_num

private theorem ecPrime10911673 : Nat.Prime 10911673 := by
  refine fastPratt 10911673 5 24 [2, 2, 2, 3, 3, 3, 3, 3, 3, 1871] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1871

private theorem ecPrime1353047453 : Nat.Prime 1353047453 := by
  refine fastPratt 1353047453 2 31 [2, 2, 31, 10911673] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime10911673

private theorem ecPrime2706094907 : Nat.Prime 2706094907 := by
  refine fastPratt 2706094907 2 32 [2, 1353047453] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1353047453

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime10909 : Nat.Prime 10909 := by norm_num

private theorem ecPrime18020140741 : Nat.Prime 18020140741 := by
  refine fastPratt 18020140741 10 35 [2, 2, 3, 3, 3, 5, 7, 19, 23, 10909] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime19 | exact ecPrime23 | exact ecPrime10909

private theorem ecPrime180201407411 : Nat.Prime 180201407411 := by
  refine fastPratt 180201407411 6 38 [2, 5, 18020140741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime18020140741

private theorem ecPrime3604028148221 : Nat.Prime 3604028148221 := by
  refine fastPratt 3604028148221 3 42 [2, 2, 5, 180201407411] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime180201407411

private theorem ecPrime7208056296443 : Nat.Prime 7208056296443 := by
  refine fastPratt 7208056296443 2 43 [2, 3604028148221] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3604028148221

private theorem ecPrime360402814822151 : Nat.Prime 360402814822151 := by
  refine fastPratt 360402814822151 19 49 [2, 5, 5, 7208056296443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7208056296443

private theorem ecPrime260013362006572013116719243000214343711091315099776543903576714909893 : Nat.Prime 260013362006572013116719243000214343711091315099776543903576714909893 := by
  refine partialOrder 260013362006572013116719243000214343711091315099776543903576714909893 8958299440872030189015313999902034462908483014312799844840815556988 202218562909267313621271578392113804 118 [2, 2, 3, 17, 163, 337, 18503, 2706094907, 360402814822151] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime163 | exact ecPrime337 | exact ecPrime18503 | exact ecPrime2706094907 | exact ecPrime360402814822151

private theorem ecPrime681077198547416025613883486250407460431430672909541037649579595248339398641511 : Nat.Prime 681077198547416025613883486250407460431430672909541037649579595248339398641511 := by
  refine fastPratt 681077198547416025613883486250407460431430672909541037649579595248339398641511 11 259 [2, 5, 7, 61, 613441, 260013362006572013116719243000214343711091315099776543903576714909893] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime61 | exact ecPrime613441 | exact ecPrime260013362006572013116719243000214343711091315099776543903576714909893

public theorem primeLeaf : Nat.Prime 681077198547416025613883486250407460431430672909541037649579595248339398641511 := ecPrime681077198547416025613883486250407460431430672909541037649579595248339398641511

end TailCertificate.DNew.P1558F2

public theorem TailCertificate.DNew.prime_681077198547416025613883486250407460431430672909541037649579595248339398641511 : Nat.Prime 681077198547416025613883486250407460431430672909541037649579595248339398641511 := TailCertificate.DNew.P1558F2.primeLeaf

#print axioms TailCertificate.DNew.prime_681077198547416025613883486250407460431430672909541037649579595248339398641511

