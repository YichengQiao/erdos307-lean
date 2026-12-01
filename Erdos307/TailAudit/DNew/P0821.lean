module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0821F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime9839 : Nat.Prime 9839 := by norm_num

private theorem ecPrime3093224177 : Nat.Prime 3093224177 := by
  refine fastPratt 3093224177 3 32 [2, 2, 2, 2, 7, 7, 401, 9839] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime401 | exact ecPrime9839

public theorem primeLeaf : Nat.Prime 3093224177 := ecPrime3093224177

end TailCertificate.DNew.P0821F0

public theorem TailCertificate.DNew.prime_3093224177 : Nat.Prime 3093224177 := TailCertificate.DNew.P0821F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3093224177


namespace TailCertificate.DNew.P0821F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime444929 : Nat.Prime 444929 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime294799 : Nat.Prime 294799 := by norm_num

private theorem ecPrime15329549 : Nat.Prime 15329549 := by
  refine fastPratt 15329549 3 24 [2, 2, 13, 294799] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime294799

private theorem ecPrime245540192652757 : Nat.Prime 245540192652757 := by
  refine fastPratt 245540192652757 2 48 [2, 2, 3, 3, 444929, 15329549] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime444929 | exact ecPrime15329549

public theorem primeLeaf : Nat.Prime 245540192652757 := ecPrime245540192652757

end TailCertificate.DNew.P0821F1

public theorem TailCertificate.DNew.prime_245540192652757 : Nat.Prime 245540192652757 := TailCertificate.DNew.P0821F1.primeLeaf

#print axioms TailCertificate.DNew.prime_245540192652757


namespace TailCertificate.DNew.P0821F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime521 : Nat.Prime 521 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime3797 : Nat.Prime 3797 := by norm_num

private theorem ecPrime11785889 : Nat.Prime 11785889 := by
  refine fastPratt 11785889 3 24 [2, 2, 2, 2, 2, 97, 3797] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime97 | exact ecPrime3797

private theorem ecPrime2286462467 : Nat.Prime 2286462467 := by
  refine fastPratt 2286462467 2 32 [2, 97, 11785889] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime97 | exact ecPrime11785889

private theorem ecPrime290664254654909 : Nat.Prime 290664254654909 := by
  refine fastPratt 290664254654909 2 49 [2, 2, 61, 521, 2286462467] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime521 | exact ecPrime2286462467

public theorem primeLeaf : Nat.Prime 290664254654909 := ecPrime290664254654909

end TailCertificate.DNew.P0821F2

public theorem TailCertificate.DNew.prime_290664254654909 : Nat.Prime 290664254654909 := TailCertificate.DNew.P0821F2.primeLeaf

#print axioms TailCertificate.DNew.prime_290664254654909


namespace TailCertificate.DNew.P0821F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime461 : Nat.Prime 461 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime397433 : Nat.Prime 397433 := by norm_num

private theorem ecPrime3849536039 : Nat.Prime 3849536039 := by
  refine fastPratt 3849536039 17 32 [2, 29, 167, 397433] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime167 | exact ecPrime397433

private theorem ecPrime7699072079 : Nat.Prime 7699072079 := by
  refine fastPratt 7699072079 29 33 [2, 3849536039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3849536039

private theorem ecPrime15398144159 : Nat.Prime 15398144159 := by
  refine fastPratt 15398144159 13 34 [2, 7699072079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7699072079

private theorem ecPrime2045738041271264439341359363 : Nat.Prime 2045738041271264439341359363 := by
  refine partialOrder 2045738041271264439341359363 1825556276270021530975306584 24149248243731198 55 [2, 3, 3, 3, 3, 3, 7, 461, 15398144159] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime461 | exact ecPrime15398144159

public theorem primeLeaf : Nat.Prime 2045738041271264439341359363 := ecPrime2045738041271264439341359363

end TailCertificate.DNew.P0821F3

public theorem TailCertificate.DNew.prime_2045738041271264439341359363 : Nat.Prime 2045738041271264439341359363 := TailCertificate.DNew.P0821F3.primeLeaf

#print axioms TailCertificate.DNew.prime_2045738041271264439341359363


namespace TailCertificate.DNew.P0821F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime1733 : Nat.Prime 1733 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime8291 : Nat.Prime 8291 := by norm_num

private theorem ecPrime1707947 : Nat.Prime 1707947 := by
  refine fastPratt 1707947 2 21 [2, 103, 8291] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime103 | exact ecPrime8291

private theorem ecPrime10247683 : Nat.Prime 10247683 := by
  refine fastPratt 10247683 2 24 [2, 3, 1707947] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1707947

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime659 : Nat.Prime 659 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime80021 : Nat.Prime 80021 := by norm_num

private theorem ecPrime24645149531834240238955512526751 : Nat.Prime 24645149531834240238955512526751 := by
  refine blsCheck 24645149531834240238955512526751 2522918455120251212073663443236 1714629972250 935893078713 8382829 935893078712 41 [2, 5, 5, 5, 13, 19, 347, 80021] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime19 | exact ecPrime347 | exact ecPrime80021

private theorem ecPrime552199220410277986794037213674382907 : Nat.Prime 552199220410277986794037213674382907 := by
  refine fastPratt 552199220410277986794037213674382907 2 119 [2, 17, 659, 24645149531834240238955512526751] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime659 | exact ecPrime24645149531834240238955512526751

private theorem ecPrime1510221870501806710662544937536136389897362998243 : Nat.Prime 1510221870501806710662544937536136389897362998243 := by
  refine fastPratt 1510221870501806710662544937536136389897362998243 2 161 [2, 7, 11, 1733, 10247683, 552199220410277986794037213674382907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime1733 | exact ecPrime10247683 | exact ecPrime552199220410277986794037213674382907

public theorem primeLeaf : Nat.Prime 1510221870501806710662544937536136389897362998243 := ecPrime1510221870501806710662544937536136389897362998243

end TailCertificate.DNew.P0821F4

public theorem TailCertificate.DNew.prime_1510221870501806710662544937536136389897362998243 : Nat.Prime 1510221870501806710662544937536136389897362998243 := TailCertificate.DNew.P0821F4.primeLeaf

#print axioms TailCertificate.DNew.prime_1510221870501806710662544937536136389897362998243

