module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2682F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime597127 : Nat.Prime 597127 := by norm_num

private theorem ecPrime32244859 : Nat.Prime 32244859 := by
  refine fastPratt 32244859 2 25 [2, 3, 3, 3, 597127] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime597127

public theorem primeLeaf : Nat.Prime 32244859 := ecPrime32244859

end TailCertificate.DNew.P2682F0

public theorem TailCertificate.DNew.prime_32244859 : Nat.Prime 32244859 := TailCertificate.DNew.P2682F0.primeLeaf

#print axioms TailCertificate.DNew.prime_32244859


namespace TailCertificate.DNew.P2682F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime307 : Nat.Prime 307 := by norm_num

private theorem ecPrime2129 : Nat.Prime 2129 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime547 : Nat.Prime 547 := by norm_num

private theorem ecPrime51719 : Nat.Prime 51719 := by norm_num

private theorem ecPrime6959412079 : Nat.Prime 6959412079 := by
  refine fastPratt 6959412079 6 33 [2, 3, 41, 547, 51719] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime547 | exact ecPrime51719

private theorem ecPrime1962554206279 : Nat.Prime 1962554206279 := by
  refine fastPratt 1962554206279 3 41 [2, 3, 47, 6959412079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime47 | exact ecPrime6959412079

private theorem ecPrime84660266914513833643 : Nat.Prime 84660266914513833643 := by
  refine fastPratt 84660266914513833643 2 67 [2, 3, 11, 307, 2129, 1962554206279] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime307 | exact ecPrime2129 | exact ecPrime1962554206279

private theorem ecPrime20826425660970403076179 : Nat.Prime 20826425660970403076179 := by
  refine fastPratt 20826425660970403076179 2 75 [2, 3, 41, 84660266914513833643] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime84660266914513833643

private theorem ecPrime874709877760756929199519 : Nat.Prime 874709877760756929199519 := by
  refine fastPratt 874709877760756929199519 3 80 [2, 3, 7, 20826425660970403076179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime20826425660970403076179

public theorem primeLeaf : Nat.Prime 874709877760756929199519 := ecPrime874709877760756929199519

end TailCertificate.DNew.P2682F1

public theorem TailCertificate.DNew.prime_874709877760756929199519 : Nat.Prime 874709877760756929199519 := TailCertificate.DNew.P2682F1.primeLeaf

#print axioms TailCertificate.DNew.prime_874709877760756929199519


namespace TailCertificate.DNew.P2682F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime10074401 : Nat.Prime 10074401 := by
  refine fastPratt 10074401 3 24 [2, 2, 2, 2, 2, 5, 5, 7, 7, 257] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime257

private theorem ecPrime76061727551 : Nat.Prime 76061727551 := by
  refine fastPratt 76061727551 19 37 [2, 5, 5, 151, 10074401] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime151 | exact ecPrime10074401

private theorem ecPrime64412564564945862350126563 : Nat.Prime 64412564564945862350126563 := by
  refine partialOrder 64412564564945862350126563 15487385550518434974329508 8671036940814 43 [2, 3, 19, 76061727551] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime76061727551

public theorem primeLeaf : Nat.Prime 64412564564945862350126563 := ecPrime64412564564945862350126563

end TailCertificate.DNew.P2682F2

public theorem TailCertificate.DNew.prime_64412564564945862350126563 : Nat.Prime 64412564564945862350126563 := TailCertificate.DNew.P2682F2.primeLeaf

#print axioms TailCertificate.DNew.prime_64412564564945862350126563


namespace TailCertificate.DNew.P2682F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime673 : Nat.Prime 673 := by norm_num

private theorem ecPrime7927 : Nat.Prime 7927 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime649783 : Nat.Prime 649783 := by norm_num

private theorem ecPrime29890019 : Nat.Prime 29890019 := by
  refine fastPratt 29890019 2 25 [2, 23, 649783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime649783

private theorem ecPrime21281647568929935299112152373194719498835908597 : Nat.Prime 21281647568929935299112152373194719498835908597 := by
  refine blsCheck 21281647568929935299112152373194719498835908597 9461372511666751210490215678824170316433150867 216226940369256444 174178422005767111 455182588017 174178422005767110 58 [2, 2, 3, 113, 673, 7927, 29890019] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime113 | exact ecPrime673 | exact ecPrime7927 | exact ecPrime29890019

public theorem primeLeaf : Nat.Prime 21281647568929935299112152373194719498835908597 := ecPrime21281647568929935299112152373194719498835908597

end TailCertificate.DNew.P2682F3

public theorem TailCertificate.DNew.prime_21281647568929935299112152373194719498835908597 : Nat.Prime 21281647568929935299112152373194719498835908597 := TailCertificate.DNew.P2682F3.primeLeaf

#print axioms TailCertificate.DNew.prime_21281647568929935299112152373194719498835908597

