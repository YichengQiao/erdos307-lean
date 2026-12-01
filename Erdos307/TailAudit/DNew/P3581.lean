module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3581F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime19699 : Nat.Prime 19699 := by norm_num

private theorem ecPrime70561819 : Nat.Prime 70561819 := by
  refine fastPratt 70561819 2 27 [2, 3, 3, 199, 19699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime199 | exact ecPrime19699

private theorem ecPrime49393273301 : Nat.Prime 49393273301 := by
  refine fastPratt 49393273301 2 36 [2, 2, 5, 5, 7, 70561819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime70561819

private theorem ecPrime592719279613 : Nat.Prime 592719279613 := by
  refine fastPratt 592719279613 5 40 [2, 2, 3, 49393273301] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime49393273301

private theorem ecPrime5927192796131 : Nat.Prime 5927192796131 := by
  refine fastPratt 5927192796131 2 43 [2, 5, 592719279613] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime592719279613

private theorem ecPrime11854385592263 : Nat.Prime 11854385592263 := by
  refine fastPratt 11854385592263 5 44 [2, 5927192796131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5927192796131

public theorem primeLeaf : Nat.Prime 11854385592263 := ecPrime11854385592263

end TailCertificate.DNew.P3581F0

public theorem TailCertificate.DNew.prime_11854385592263 : Nat.Prime 11854385592263 := TailCertificate.DNew.P3581F0.primeLeaf

#print axioms TailCertificate.DNew.prime_11854385592263


namespace TailCertificate.DNew.P3581F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime691 : Nat.Prime 691 := by norm_num

private theorem ecPrime11987 : Nat.Prime 11987 := by norm_num

private theorem ecPrime458863 : Nat.Prime 458863 := by norm_num

private theorem ecPrime6867497343511639771 : Nat.Prime 6867497343511639771 := by
  refine fastPratt 6867497343511639771 33 63 [2, 3, 5, 13, 41, 113, 691, 11987, 458863] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime41 | exact ecPrime113 | exact ecPrime691 | exact ecPrime11987 | exact ecPrime458863

private theorem ecPrime48402670676857518037189681 : Nat.Prime 48402670676857518037189681 := by
  refine fastPratt 48402670676857518037189681 11 86 [2, 2, 2, 2, 3, 3, 3, 5, 13, 251, 6867497343511639771] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime251 | exact ecPrime6867497343511639771

public theorem primeLeaf : Nat.Prime 48402670676857518037189681 := ecPrime48402670676857518037189681

end TailCertificate.DNew.P3581F1

public theorem TailCertificate.DNew.prime_48402670676857518037189681 : Nat.Prime 48402670676857518037189681 := TailCertificate.DNew.P3581F1.primeLeaf

#print axioms TailCertificate.DNew.prime_48402670676857518037189681


namespace TailCertificate.DNew.P3581F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime97943 : Nat.Prime 97943 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime521 : Nat.Prime 521 := by norm_num

private theorem ecPrime439763 : Nat.Prime 439763 := by norm_num

private theorem ecPrime1673942683357280411979175403 : Nat.Prime 1673942683357280411979175403 := by
  refine blsCheck 1673942683357280411979175403 1426614662576298983919814176 5957029598 28400799 47171650 28400795 33 [2, 13, 521, 439763] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime521 | exact ecPrime439763

private theorem ecPrime33445997520156671539657180805189917 : Nat.Prime 33445997520156671539657180805189917 := by
  refine fastPratt 33445997520156671539657180805189917 2 115 [2, 2, 3, 17, 97943, 1673942683357280411979175403] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime97943 | exact ecPrime1673942683357280411979175403

private theorem ecPrime133783990080626686158628723220759669 : Nat.Prime 133783990080626686158628723220759669 := by
  refine fastPratt 133783990080626686158628723220759669 2 117 [2, 2, 33445997520156671539657180805189917] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime33445997520156671539657180805189917

public theorem primeLeaf : Nat.Prime 133783990080626686158628723220759669 := ecPrime133783990080626686158628723220759669

end TailCertificate.DNew.P3581F2

public theorem TailCertificate.DNew.prime_133783990080626686158628723220759669 : Nat.Prime 133783990080626686158628723220759669 := TailCertificate.DNew.P3581F2.primeLeaf

#print axioms TailCertificate.DNew.prime_133783990080626686158628723220759669


namespace TailCertificate.DNew.P3581F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime5519 : Nat.Prime 5519 := by norm_num

private theorem ecPrime18149 : Nat.Prime 18149 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime1156429 : Nat.Prime 1156429 := by
  refine fastPratt 1156429 2 21 [2, 2, 3, 3, 7, 13, 353] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime353

private theorem ecPrime15277958518289712427418412718101434519 : Nat.Prime 15277958518289712427418412718101434519 := by
  refine blsCheck 15277958518289712427418412718101434519 9861043305261289757434810166170827146 128111228470202894 111978774433821377 930 111978774433821376 57 [2, 7, 79, 5519, 18149, 1156429] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime79 | exact ecPrime5519 | exact ecPrime18149 | exact ecPrime1156429

public theorem primeLeaf : Nat.Prime 15277958518289712427418412718101434519 := ecPrime15277958518289712427418412718101434519

end TailCertificate.DNew.P3581F3

public theorem TailCertificate.DNew.prime_15277958518289712427418412718101434519 : Nat.Prime 15277958518289712427418412718101434519 := TailCertificate.DNew.P3581F3.primeLeaf

#print axioms TailCertificate.DNew.prime_15277958518289712427418412718101434519

