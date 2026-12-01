module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1090F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime810871 : Nat.Prime 810871 := by norm_num

public theorem primeLeaf : Nat.Prime 810871 := ecPrime810871

end TailCertificate.DNew.P1090F0

public theorem TailCertificate.DNew.prime_810871 : Nat.Prime 810871 := TailCertificate.DNew.P1090F0.primeLeaf

#print axioms TailCertificate.DNew.prime_810871


namespace TailCertificate.DNew.P1090F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime433 : Nat.Prime 433 := by norm_num

private theorem ecPrime2521 : Nat.Prime 2521 := by norm_num

private theorem ecPrime988711 : Nat.Prime 988711 := by norm_num

private theorem ecPrime438306174042459003889 : Nat.Prime 438306174042459003889 := by
  refine partialOrder 438306174042459003889 135003877570959100132 119641940688 37 [2, 2, 2, 2, 3, 2521, 988711] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2521 | exact ecPrime988711

private theorem ecPrime4716196348005561004795834451 : Nat.Prime 4716196348005561004795834451 := by
  refine fastPratt 4716196348005561004795834451 2 92 [2, 5, 5, 7, 71, 433, 438306174042459003889] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime71 | exact ecPrime433 | exact ecPrime438306174042459003889

private theorem ecPrime1358264548225601569381200321889 : Nat.Prime 1358264548225601569381200321889 := by
  refine fastPratt 1358264548225601569381200321889 17 101 [2, 2, 2, 2, 2, 3, 3, 4716196348005561004795834451] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4716196348005561004795834451

public theorem primeLeaf : Nat.Prime 1358264548225601569381200321889 := ecPrime1358264548225601569381200321889

end TailCertificate.DNew.P1090F1

public theorem TailCertificate.DNew.prime_1358264548225601569381200321889 : Nat.Prime 1358264548225601569381200321889 := TailCertificate.DNew.P1090F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1358264548225601569381200321889


namespace TailCertificate.DNew.P1090F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1259 : Nat.Prime 1259 := by norm_num

private theorem ecPrime37013 : Nat.Prime 37013 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23567 : Nat.Prime 23567 := by norm_num

private theorem ecPrime1555423 : Nat.Prime 1555423 := by
  refine fastPratt 1555423 5 21 [2, 3, 11, 23567] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime23567

private theorem ecPrime10471107637 : Nat.Prime 10471107637 := by
  refine fastPratt 10471107637 2 34 [2, 2, 3, 3, 11, 17, 1555423] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime17 | exact ecPrime1555423

private theorem ecPrime1559 : Nat.Prime 1559 := by norm_num

private theorem ecPrime593029 : Nat.Prime 593029 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime751 : Nat.Prime 751 := by norm_num

private theorem ecPrime7223119 : Nat.Prime 7223119 := by
  refine fastPratt 7223119 3 23 [2, 3, 7, 229, 751] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime229 | exact ecPrime751

private theorem ecPrime19985506642791335370237972695265595495216804423457387189 : Nat.Prime 19985506642791335370237972695265595495216804423457387189 := by
  refine blsCheck 19985506642791335370237972695265595495216804423457387189 16496172700688500797479782943103240158931908290881176840 3232154990822876756 3174910112070198721 1913069755671811142 3174910112070198719 62 [2, 2, 11, 11, 1559, 593029, 7223119] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime1559 | exact ecPrime593029 | exact ecPrime7223119

private theorem ecPrime602431382956127536109727398973866621255937365411645983853992079983146289550257 : Nat.Prime 602431382956127536109727398973866621255937365411645983853992079983146289550257 := by
  refine fastPratt 602431382956127536109727398973866621255937365411645983853992079983146289550257 10 259 [2, 2, 2, 2, 3, 3, 3, 11, 13, 1259, 37013, 10471107637, 19985506642791335370237972695265595495216804423457387189] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime13 | exact ecPrime1259 | exact ecPrime37013 | exact ecPrime10471107637 | exact ecPrime19985506642791335370237972695265595495216804423457387189

public theorem primeLeaf : Nat.Prime 602431382956127536109727398973866621255937365411645983853992079983146289550257 := ecPrime602431382956127536109727398973866621255937365411645983853992079983146289550257

end TailCertificate.DNew.P1090F2

public theorem TailCertificate.DNew.prime_602431382956127536109727398973866621255937365411645983853992079983146289550257 : Nat.Prime 602431382956127536109727398973866621255937365411645983853992079983146289550257 := TailCertificate.DNew.P1090F2.primeLeaf

#print axioms TailCertificate.DNew.prime_602431382956127536109727398973866621255937365411645983853992079983146289550257

