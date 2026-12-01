module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3496F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime373 : Nat.Prime 373 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime3733 : Nat.Prime 3733 := by norm_num

private theorem ecPrime1515599 : Nat.Prime 1515599 := by
  refine fastPratt 1515599 7 21 [2, 7, 29, 3733] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime29 | exact ecPrime3733

private theorem ecPrime163684693 : Nat.Prime 163684693 := by
  refine fastPratt 163684693 2 28 [2, 2, 3, 3, 3, 1515599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1515599

private theorem ecPrime1636846931 : Nat.Prime 1636846931 := by
  refine fastPratt 1636846931 6 31 [2, 5, 163684693] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime163684693

private theorem ecPrime689914612947191 : Nat.Prime 689914612947191 := by
  refine fastPratt 689914612947191 7 50 [2, 5, 113, 373, 1636846931] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime113 | exact ecPrime373 | exact ecPrime1636846931

public theorem primeLeaf : Nat.Prime 689914612947191 := ecPrime689914612947191

end TailCertificate.DNew.P3496F0

public theorem TailCertificate.DNew.prime_689914612947191 : Nat.Prime 689914612947191 := TailCertificate.DNew.P3496F0.primeLeaf

#print axioms TailCertificate.DNew.prime_689914612947191


namespace TailCertificate.DNew.P3496F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime8573 : Nat.Prime 8573 := by norm_num

private theorem ecPrime5829641 : Nat.Prime 5829641 := by
  refine fastPratt 5829641 3 23 [2, 2, 2, 5, 17, 8573] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime8573

private theorem ecPrime1985154839135180800466443 : Nat.Prime 1985154839135180800466443 := by
  refine blsCheck 1985154839135180800466443 1937484578175577388357125 244844922 35847359 33114041 35847357 28 [2, 3, 7, 5829641] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime5829641

public theorem primeLeaf : Nat.Prime 1985154839135180800466443 := ecPrime1985154839135180800466443

end TailCertificate.DNew.P3496F1

public theorem TailCertificate.DNew.prime_1985154839135180800466443 : Nat.Prime 1985154839135180800466443 := TailCertificate.DNew.P3496F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1985154839135180800466443


namespace TailCertificate.DNew.P3496F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime523 : Nat.Prime 523 := by norm_num

private theorem ecPrime35153 : Nat.Prime 35153 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime9787 : Nat.Prime 9787 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime1889 : Nat.Prime 1889 := by norm_num

private theorem ecPrime19838279 : Nat.Prime 19838279 := by
  refine fastPratt 19838279 13 25 [2, 59, 89, 1889] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime89 | exact ecPrime1889

private theorem ecPrime476118697 : Nat.Prime 476118697 := by
  refine fastPratt 476118697 7 29 [2, 2, 2, 3, 19838279] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19838279

private theorem ecPrime885357000632411 : Nat.Prime 885357000632411 := by
  refine fastPratt 885357000632411 2 50 [2, 5, 19, 9787, 476118697] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime9787 | exact ecPrime476118697

private theorem ecPrime18201169219001105339 : Nat.Prime 18201169219001105339 := by
  refine fastPratt 18201169219001105339 2 64 [2, 19, 541, 885357000632411] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime541 | exact ecPrime885357000632411

private theorem ecPrime163968132537639736512473056091 : Nat.Prime 163968132537639736512473056091 := by
  refine fastPratt 163968132537639736512473056091 2 98 [2, 5, 7, 7, 523, 35153, 18201169219001105339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime523 | exact ecPrime35153 | exact ecPrime18201169219001105339

public theorem primeLeaf : Nat.Prime 163968132537639736512473056091 := ecPrime163968132537639736512473056091

end TailCertificate.DNew.P3496F2

public theorem TailCertificate.DNew.prime_163968132537639736512473056091 : Nat.Prime 163968132537639736512473056091 := TailCertificate.DNew.P3496F2.primeLeaf

#print axioms TailCertificate.DNew.prime_163968132537639736512473056091


namespace TailCertificate.DNew.P3496F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime947 : Nat.Prime 947 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime349 : Nat.Prime 349 := by norm_num

private theorem ecPrime169583 : Nat.Prime 169583 := by norm_num

private theorem ecPrime1420427209 : Nat.Prime 1420427209 := by
  refine fastPratt 1420427209 13 31 [2, 2, 2, 3, 349, 169583] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime349 | exact ecPrime169583

private theorem ecPrime943163666777 : Nat.Prime 943163666777 := by
  refine fastPratt 943163666777 3 40 [2, 2, 2, 83, 1420427209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime83 | exact ecPrime1420427209

private theorem ecPrime3030468486801087543745991139744379706413628719 : Nat.Prime 3030468486801087543745991139744379706413628719 := by
  refine blsCheck 3030468486801087543745991139744379706413628719 2480935391696266532496219038078271462648667670 35493027587494051422 16381278734726042747 2405601 16381278734726042746 65 [2, 3, 37, 179, 947, 943163666777] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime179 | exact ecPrime947 | exact ecPrime943163666777

public theorem primeLeaf : Nat.Prime 3030468486801087543745991139744379706413628719 := ecPrime3030468486801087543745991139744379706413628719

end TailCertificate.DNew.P3496F3

public theorem TailCertificate.DNew.prime_3030468486801087543745991139744379706413628719 : Nat.Prime 3030468486801087543745991139744379706413628719 := TailCertificate.DNew.P3496F3.primeLeaf

#print axioms TailCertificate.DNew.prime_3030468486801087543745991139744379706413628719

