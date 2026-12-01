module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1144F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime624391 : Nat.Prime 624391 := by norm_num

private theorem ecPrime103648907 : Nat.Prime 103648907 := by
  refine fastPratt 103648907 2 27 [2, 83, 624391] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime83 | exact ecPrime624391

private theorem ecPrime14303549167 : Nat.Prime 14303549167 := by
  refine fastPratt 14303549167 3 34 [2, 3, 23, 103648907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime103648907

public theorem primeLeaf : Nat.Prime 14303549167 := ecPrime14303549167

end TailCertificate.DNew.P1144F0

public theorem TailCertificate.DNew.prime_14303549167 : Nat.Prime 14303549167 := TailCertificate.DNew.P1144F0.primeLeaf

#print axioms TailCertificate.DNew.prime_14303549167


namespace TailCertificate.DNew.P1144F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime691 : Nat.Prime 691 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime10733 : Nat.Prime 10733 := by norm_num

private theorem ecPrime583700574091 : Nat.Prime 583700574091 := by
  refine fastPratt 583700574091 12 40 [2, 3, 5, 23, 269, 293, 10733] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime269 | exact ecPrime293 | exact ecPrime10733

private theorem ecPrime3502203444547 : Nat.Prime 3502203444547 := by
  refine fastPratt 3502203444547 2 42 [2, 3, 583700574091] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime583700574091

private theorem ecPrime21034233887949283 : Nat.Prime 21034233887949283 := by
  refine fastPratt 21034233887949283 5 55 [2, 3, 7, 11, 13, 3502203444547] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime13 | exact ecPrime3502203444547

private theorem ecPrime6337109848825808185109 : Nat.Prime 6337109848825808185109 := by
  refine fastPratt 6337109848825808185109 2 73 [2, 2, 109, 691, 21034233887949283] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime109 | exact ecPrime691 | exact ecPrime21034233887949283

public theorem primeLeaf : Nat.Prime 6337109848825808185109 := ecPrime6337109848825808185109

end TailCertificate.DNew.P1144F1

public theorem TailCertificate.DNew.prime_6337109848825808185109 : Nat.Prime 6337109848825808185109 := TailCertificate.DNew.P1144F1.primeLeaf

#print axioms TailCertificate.DNew.prime_6337109848825808185109


namespace TailCertificate.DNew.P1144F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime2659 : Nat.Prime 2659 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime1787 : Nat.Prime 1787 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime503 : Nat.Prime 503 := by norm_num

private theorem ecPrime6401636737 : Nat.Prime 6401636737 := by
  refine fastPratt 6401636737 5 33 [2, 2, 2, 2, 2, 2, 2, 3, 11, 23, 131, 503] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime23 | exact ecPrime131 | exact ecPrime503

private theorem ecPrime91517798792153 : Nat.Prime 91517798792153 := by
  refine fastPratt 91517798792153 3 47 [2, 2, 2, 1787, 6401636737] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1787 | exact ecPrime6401636737

private theorem ecPrime11165171452642667 : Nat.Prime 11165171452642667 := by
  refine fastPratt 11165171452642667 2 54 [2, 61, 91517798792153] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime91517798792153

private theorem ecPrime80755916821770426675971209 : Nat.Prime 80755916821770426675971209 := by
  refine fastPratt 80755916821770426675971209 7 87 [2, 2, 2, 3, 17, 59, 113, 2659, 11165171452642667] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime59 | exact ecPrime113 | exact ecPrime2659 | exact ecPrime11165171452642667

private theorem ecPrime183477443019062409407806586849 : Nat.Prime 183477443019062409407806586849 := by
  refine fastPratt 183477443019062409407806586849 3 98 [2, 2, 2, 2, 2, 71, 80755916821770426675971209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime71 | exact ecPrime80755916821770426675971209

public theorem primeLeaf : Nat.Prime 183477443019062409407806586849 := ecPrime183477443019062409407806586849

end TailCertificate.DNew.P1144F2

public theorem TailCertificate.DNew.prime_183477443019062409407806586849 : Nat.Prime 183477443019062409407806586849 := TailCertificate.DNew.P1144F2.primeLeaf

#print axioms TailCertificate.DNew.prime_183477443019062409407806586849


namespace TailCertificate.DNew.P1144F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime1531 : Nat.Prime 1531 := by norm_num

private theorem ecPrime69939143 : Nat.Prime 69939143 := by
  refine fastPratt 69939143 5 27 [2, 7, 13, 251, 1531] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime251 | exact ecPrime1531

private theorem ecPrime293324765743 : Nat.Prime 293324765743 := by
  refine fastPratt 293324765743 3 39 [2, 3, 3, 233, 69939143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime233 | exact ecPrime69939143

private theorem ecPrime15212773927130903865269623612065746269027282153 : Nat.Prime 15212773927130903865269623612065746269027282153 := by
  refine blsCheck 15212773927130903865269623612065746269027282153 8155632358718534668133214477863030967309499959 1008584300717612808 482001434763018365 14954916888 482001434763018364 60 [2, 2, 2, 3, 7, 97, 211, 293324765743] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime97 | exact ecPrime211 | exact ecPrime293324765743

public theorem primeLeaf : Nat.Prime 15212773927130903865269623612065746269027282153 := ecPrime15212773927130903865269623612065746269027282153

end TailCertificate.DNew.P1144F3

public theorem TailCertificate.DNew.prime_15212773927130903865269623612065746269027282153 : Nat.Prime 15212773927130903865269623612065746269027282153 := TailCertificate.DNew.P1144F3.primeLeaf

#print axioms TailCertificate.DNew.prime_15212773927130903865269623612065746269027282153

