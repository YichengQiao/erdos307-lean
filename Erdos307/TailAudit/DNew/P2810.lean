module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2810F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime168277 : Nat.Prime 168277 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime6599 : Nat.Prime 6599 := by norm_num

private theorem ecPrime7771193569 : Nat.Prime 7771193569 := by
  refine fastPratt 7771193569 7 33 [2, 2, 2, 2, 2, 3, 3, 3, 29, 47, 6599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime47 | exact ecPrime6599

private theorem ecPrime5230852560842453 : Nat.Prime 5230852560842453 := by
  refine fastPratt 5230852560842453 2 53 [2, 2, 168277, 7771193569] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime168277 | exact ecPrime7771193569

private theorem ecPrime31385115365054719 : Nat.Prime 31385115365054719 := by
  refine fastPratt 31385115365054719 3 55 [2, 3, 5230852560842453] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5230852560842453

public theorem primeLeaf : Nat.Prime 31385115365054719 := ecPrime31385115365054719

end TailCertificate.DNew.P2810F0

public theorem TailCertificate.DNew.prime_31385115365054719 : Nat.Prime 31385115365054719 := TailCertificate.DNew.P2810F0.primeLeaf

#print axioms TailCertificate.DNew.prime_31385115365054719


namespace TailCertificate.DNew.P2810F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime4621 : Nat.Prime 4621 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime105751 : Nat.Prime 105751 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime1432801 : Nat.Prime 1432801 := by
  refine fastPratt 1432801 7 21 [2, 2, 2, 2, 2, 3, 3, 5, 5, 199] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime199

private theorem ecPrime197726539 : Nat.Prime 197726539 := by
  refine fastPratt 197726539 2 28 [2, 3, 23, 1432801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime1432801

private theorem ecPrime1840060571869433 : Nat.Prime 1840060571869433 := by
  refine fastPratt 1840060571869433 6 51 [2, 2, 2, 11, 105751, 197726539] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime105751 | exact ecPrime197726539

private theorem ecPrime1571411728376495783 : Nat.Prime 1571411728376495783 := by
  refine fastPratt 1571411728376495783 5 61 [2, 7, 61, 1840060571869433] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime61 | exact ecPrime1840060571869433

private theorem ecPrime50285175308047865057 : Nat.Prime 50285175308047865057 := by
  refine fastPratt 50285175308047865057 3 66 [2, 2, 2, 2, 2, 1571411728376495783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1571411728376495783

private theorem ecPrime6041562672560718795138323 : Nat.Prime 6041562672560718795138323 := by
  refine fastPratt 6041562672560718795138323 2 83 [2, 13, 4621, 50285175308047865057] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime4621 | exact ecPrime50285175308047865057

public theorem primeLeaf : Nat.Prime 6041562672560718795138323 := ecPrime6041562672560718795138323

end TailCertificate.DNew.P2810F1

public theorem TailCertificate.DNew.prime_6041562672560718795138323 : Nat.Prime 6041562672560718795138323 := TailCertificate.DNew.P2810F1.primeLeaf

#print axioms TailCertificate.DNew.prime_6041562672560718795138323


namespace TailCertificate.DNew.P2810F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1291 : Nat.Prime 1291 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime611207 : Nat.Prime 611207 := by norm_num

private theorem ecPrime243260387 : Nat.Prime 243260387 := by
  refine fastPratt 243260387 2 28 [2, 199, 611207] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime199 | exact ecPrime611207

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime10163 : Nat.Prime 10163 := by norm_num

private theorem ecPrime126734134451 : Nat.Prime 126734134451 := by
  refine fastPratt 126734134451 2 37 [2, 5, 5, 7, 11, 41, 79, 10163] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime41 | exact ecPrime79 | exact ecPrime10163

private theorem ecPrime4961493675751380267204453360742723518588630666929395201226856762853 : Nat.Prime 4961493675751380267204453360742723518588630666929395201226856762853 := by
  refine blsCheck 4961493675751380267204453360742723518588630666929395201226856762853 936068796874322160159502140478347783836785219631042163163529610533 90268097414574224624825556 64170737768199435564396665 608897042030067 64170737768199435564396664 87 [2, 2, 3, 3, 3, 3, 7, 1291, 243260387, 126734134451] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1291 | exact ecPrime243260387 | exact ecPrime126734134451

public theorem primeLeaf : Nat.Prime 4961493675751380267204453360742723518588630666929395201226856762853 := ecPrime4961493675751380267204453360742723518588630666929395201226856762853

end TailCertificate.DNew.P2810F2

public theorem TailCertificate.DNew.prime_4961493675751380267204453360742723518588630666929395201226856762853 : Nat.Prime 4961493675751380267204453360742723518588630666929395201226856762853 := TailCertificate.DNew.P2810F2.primeLeaf

#print axioms TailCertificate.DNew.prime_4961493675751380267204453360742723518588630666929395201226856762853

