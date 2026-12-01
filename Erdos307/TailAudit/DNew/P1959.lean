module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1959F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime337 : Nat.Prime 337 := by norm_num

private theorem ecPrime6703 : Nat.Prime 6703 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime271603 : Nat.Prime 271603 := by norm_num

private theorem ecPrime11407327 : Nat.Prime 11407327 := by
  refine fastPratt 11407327 3 24 [2, 3, 7, 271603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime271603

private theorem ecPrime730068929 : Nat.Prime 730068929 := by
  refine fastPratt 730068929 3 30 [2, 2, 2, 2, 2, 2, 11407327] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11407327

private theorem ecPrime14783895812251 : Nat.Prime 14783895812251 := by
  refine fastPratt 14783895812251 2 44 [2, 3, 3, 3, 3, 5, 5, 5, 730068929] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime730068929

private theorem ecPrime14348049174436535220840787221923908205328607 : Nat.Prime 14348049174436535220840787221923908205328607 := by
  refine partialOrder 14348049174436535220840787221923908205328607 9191173323344722683743008028392742428396246 307973345940168261491742 79 [2, 3, 29, 53, 337, 6703, 14783895812251] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime53 | exact ecPrime337 | exact ecPrime6703 | exact ecPrime14783895812251

public theorem primeLeaf : Nat.Prime 14348049174436535220840787221923908205328607 := ecPrime14348049174436535220840787221923908205328607

end TailCertificate.DNew.P1959F0

public theorem TailCertificate.DNew.prime_14348049174436535220840787221923908205328607 : Nat.Prime 14348049174436535220840787221923908205328607 := TailCertificate.DNew.P1959F0.primeLeaf

#print axioms TailCertificate.DNew.prime_14348049174436535220840787221923908205328607


namespace TailCertificate.DNew.P1959F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime26321 : Nat.Prime 26321 := by norm_num

private theorem ecPrime16266379 : Nat.Prime 16266379 := by
  refine fastPratt 16266379 2 24 [2, 3, 103, 26321] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime103 | exact ecPrime26321

private theorem ecPrime2732751673 : Nat.Prime 2732751673 := by
  refine fastPratt 2732751673 5 32 [2, 2, 2, 3, 7, 16266379] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime16266379

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime821 : Nat.Prime 821 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime92699 : Nat.Prime 92699 := by norm_num

private theorem ecPrime1112389 : Nat.Prime 1112389 := by
  refine fastPratt 1112389 2 21 [2, 2, 3, 92699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime92699

private theorem ecPrime86766343 : Nat.Prime 86766343 := by
  refine fastPratt 86766343 3 27 [2, 3, 13, 1112389] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime1112389

private theorem ecPrime142470335207 : Nat.Prime 142470335207 := by
  refine fastPratt 142470335207 5 38 [2, 821, 86766343] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime821 | exact ecPrime86766343

private theorem ecPrime35332643131337 : Nat.Prime 35332643131337 := by
  refine fastPratt 35332643131337 3 46 [2, 2, 2, 31, 142470335207] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime142470335207

private theorem ecPrime1128260095313717490139002562476844877820053677750530677389493321 : Nat.Prime 1128260095313717490139002562476844877820053677750530677389493321 := by
  refine blsCheck 1128260095313717490139002562476844877820053677750530677389493321 710679174210128822401598629414843082191054645199398108615493837 3862213585146925819072040 894033225707084410087053 75637410820297 894033225707084410087052 82 [2, 2, 2, 5, 2732751673, 35332643131337] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime2732751673 | exact ecPrime35332643131337

public theorem primeLeaf : Nat.Prime 1128260095313717490139002562476844877820053677750530677389493321 := ecPrime1128260095313717490139002562476844877820053677750530677389493321

end TailCertificate.DNew.P1959F1

public theorem TailCertificate.DNew.prime_1128260095313717490139002562476844877820053677750530677389493321 : Nat.Prime 1128260095313717490139002562476844877820053677750530677389493321 := TailCertificate.DNew.P1959F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1128260095313717490139002562476844877820053677750530677389493321

