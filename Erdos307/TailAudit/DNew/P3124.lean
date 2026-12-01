module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3124F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime2459 : Nat.Prime 2459 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3923 : Nat.Prime 3923 := by norm_num

private theorem ecPrime2196881 : Nat.Prime 2196881 := by
  refine fastPratt 2196881 15 22 [2, 2, 2, 2, 5, 7, 3923] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime3923

private theorem ecPrime79087717 : Nat.Prime 79087717 := by
  refine fastPratt 79087717 5 27 [2, 2, 3, 3, 2196881] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2196881

private theorem ecPrime16724995864859 : Nat.Prime 16724995864859 := by
  refine fastPratt 16724995864859 6 44 [2, 43, 2459, 79087717] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime2459 | exact ecPrime79087717

private theorem ecPrime1839749545134491 : Nat.Prime 1839749545134491 := by
  refine fastPratt 1839749545134491 2 51 [2, 5, 11, 16724995864859] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime16724995864859

public theorem primeLeaf : Nat.Prime 1839749545134491 := ecPrime1839749545134491

end TailCertificate.DNew.P3124F0

public theorem TailCertificate.DNew.prime_1839749545134491 : Nat.Prime 1839749545134491 := TailCertificate.DNew.P3124F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1839749545134491


namespace TailCertificate.DNew.P3124F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime739 : Nat.Prime 739 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime281 : Nat.Prime 281 := by norm_num

private theorem ecPrime64271 : Nat.Prime 64271 := by norm_num

private theorem ecPrime5141681 : Nat.Prime 5141681 := by
  refine fastPratt 5141681 3 23 [2, 2, 2, 2, 5, 64271] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime64271

private theorem ecPrime10283363 : Nat.Prime 10283363 := by
  refine fastPratt 10283363 2 24 [2, 5141681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5141681

private theorem ecPrime20566727 : Nat.Prime 20566727 := by
  refine fastPratt 20566727 5 25 [2, 10283363] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime10283363

private theorem ecPrime2225150062501889 : Nat.Prime 2225150062501889 := by
  refine fastPratt 2225150062501889 3 51 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 47, 281, 20566727] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime281 | exact ecPrime20566727

private theorem ecPrime98663153771333758261 : Nat.Prime 98663153771333758261 := by
  refine fastPratt 98663153771333758261 2 67 [2, 2, 3, 5, 739, 2225150062501889] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime739 | exact ecPrime2225150062501889

public theorem primeLeaf : Nat.Prime 98663153771333758261 := ecPrime98663153771333758261

end TailCertificate.DNew.P3124F1

public theorem TailCertificate.DNew.prime_98663153771333758261 : Nat.Prime 98663153771333758261 := TailCertificate.DNew.P3124F1.primeLeaf

#print axioms TailCertificate.DNew.prime_98663153771333758261


namespace TailCertificate.DNew.P3124F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime521503 : Nat.Prime 521503 := by norm_num

private theorem ecPrime1208333882237201527552761899161 : Nat.Prime 1208333882237201527552761899161 := by
  refine blsCheck 1208333882237201527552761899161 979352876262994980808837462976 14831545320 10845656263 5493057525 10845656261 34 [2, 2, 2, 3, 3, 5, 79, 521503] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime79 | exact ecPrime521503

public theorem primeLeaf : Nat.Prime 1208333882237201527552761899161 := ecPrime1208333882237201527552761899161

end TailCertificate.DNew.P3124F2

public theorem TailCertificate.DNew.prime_1208333882237201527552761899161 : Nat.Prime 1208333882237201527552761899161 := TailCertificate.DNew.P3124F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1208333882237201527552761899161


namespace TailCertificate.DNew.P3124F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23081 : Nat.Prime 23081 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime168541 : Nat.Prime 168541 := by norm_num

private theorem ecPrime5056231 : Nat.Prime 5056231 := by
  refine fastPratt 5056231 6 23 [2, 3, 5, 168541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime168541

private theorem ecPrime182024317 : Nat.Prime 182024317 := by
  refine fastPratt 182024317 2 28 [2, 2, 3, 3, 5056231] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5056231

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime283 : Nat.Prime 283 := by norm_num

private theorem ecPrime303151 : Nat.Prime 303151 := by norm_num

private theorem ecPrime2490647503545627754827382601831 : Nat.Prime 2490647503545627754827382601831 := by
  refine blsCheck 2490647503545627754827382601831 493165730525204569668114492312 17974225980830 4411391770231 7709 4411391770230 45 [2, 5, 7, 41, 73, 283, 303151] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime41 | exact ecPrime73 | exact ecPrime283 | exact ecPrime303151

private theorem ecPrime62783792867059654830018919514148001742997523 : Nat.Prime 62783792867059654830018919514148001742997523 := by
  refine fastPratt 62783792867059654830018919514148001742997523 5 146 [2, 3, 23081, 182024317, 2490647503545627754827382601831] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23081 | exact ecPrime182024317 | exact ecPrime2490647503545627754827382601831

public theorem primeLeaf : Nat.Prime 62783792867059654830018919514148001742997523 := ecPrime62783792867059654830018919514148001742997523

end TailCertificate.DNew.P3124F3

public theorem TailCertificate.DNew.prime_62783792867059654830018919514148001742997523 : Nat.Prime 62783792867059654830018919514148001742997523 := TailCertificate.DNew.P3124F3.primeLeaf

#print axioms TailCertificate.DNew.prime_62783792867059654830018919514148001742997523

