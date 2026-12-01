module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3183F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2423 : Nat.Prime 2423 := by norm_num

public theorem primeLeaf : Nat.Prime 2423 := ecPrime2423

end TailCertificate.DNew.P3183F0

public theorem TailCertificate.DNew.prime_2423 : Nat.Prime 2423 := TailCertificate.DNew.P3183F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2423


namespace TailCertificate.DNew.P3183F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime5857 : Nat.Prime 5857 := by norm_num

private theorem ecPrime4076473 : Nat.Prime 4076473 := by
  refine fastPratt 4076473 5 22 [2, 2, 2, 3, 29, 5857] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime5857

public theorem primeLeaf : Nat.Prime 4076473 := ecPrime4076473

end TailCertificate.DNew.P3183F1

public theorem TailCertificate.DNew.prime_4076473 : Nat.Prime 4076473 := TailCertificate.DNew.P3183F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4076473


namespace TailCertificate.DNew.P3183F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime804743 : Nat.Prime 804743 := by norm_num

private theorem ecPrime262346219 : Nat.Prime 262346219 := by
  refine fastPratt 262346219 2 28 [2, 163, 804743] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime163 | exact ecPrime804743

public theorem primeLeaf : Nat.Prime 262346219 := ecPrime262346219

end TailCertificate.DNew.P3183F2

public theorem TailCertificate.DNew.prime_262346219 : Nat.Prime 262346219 := TailCertificate.DNew.P3183F2.primeLeaf

#print axioms TailCertificate.DNew.prime_262346219


namespace TailCertificate.DNew.P3183F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime90527 : Nat.Prime 90527 := by norm_num

private theorem ecPrime1108050481 : Nat.Prime 1108050481 := by
  refine fastPratt 1108050481 14 31 [2, 2, 2, 2, 3, 3, 5, 17, 90527] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime90527

public theorem primeLeaf : Nat.Prime 1108050481 := ecPrime1108050481

end TailCertificate.DNew.P3183F3

public theorem TailCertificate.DNew.prime_1108050481 : Nat.Prime 1108050481 := TailCertificate.DNew.P3183F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1108050481


namespace TailCertificate.DNew.P3183F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime2254121 : Nat.Prime 2254121 := by
  refine fastPratt 2254121 3 22 [2, 2, 2, 5, 11, 47, 109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime47 | exact ecPrime109

private theorem ecPrime4508243 : Nat.Prime 4508243 := by
  refine fastPratt 4508243 2 23 [2, 2254121] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2254121

private theorem ecPrime288499 : Nat.Prime 288499 := by norm_num

private theorem ecPrime27118907 : Nat.Prime 27118907 := by
  refine fastPratt 27118907 2 25 [2, 47, 288499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime288499

private theorem ecPrime1467103471804813 : Nat.Prime 1467103471804813 := by
  refine fastPratt 1467103471804813 2 51 [2, 2, 3, 4508243, 27118907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4508243 | exact ecPrime27118907

private theorem ecPrime5868413887219253 : Nat.Prime 5868413887219253 := by
  refine fastPratt 5868413887219253 2 53 [2, 2, 1467103471804813] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1467103471804813

private theorem ecPrime668999183142994843 : Nat.Prime 668999183142994843 := by
  refine fastPratt 668999183142994843 2 60 [2, 3, 19, 5868413887219253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime5868413887219253

private theorem ecPrime75627681657582995021779 : Nat.Prime 75627681657582995021779 := by
  refine fastPratt 75627681657582995021779 10 77 [2, 3, 83, 227, 668999183142994843] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime83 | exact ecPrime227 | exact ecPrime668999183142994843

public theorem primeLeaf : Nat.Prime 75627681657582995021779 := ecPrime75627681657582995021779

end TailCertificate.DNew.P3183F4

public theorem TailCertificate.DNew.prime_75627681657582995021779 : Nat.Prime 75627681657582995021779 := TailCertificate.DNew.P3183F4.primeLeaf

#print axioms TailCertificate.DNew.prime_75627681657582995021779


namespace TailCertificate.DNew.P3183F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime358783 : Nat.Prime 358783 := by norm_num

private theorem ecPrime4460390257 : Nat.Prime 4460390257 := by
  refine fastPratt 4460390257 10 33 [2, 2, 2, 2, 3, 7, 37, 358783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime37 | exact ecPrime358783

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime319289 : Nat.Prime 319289 := by norm_num

private theorem ecPrime1410842304301 : Nat.Prime 1410842304301 := by
  refine fastPratt 1410842304301 6 41 [2, 2, 3, 5, 5, 11, 13, 103, 319289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime13 | exact ecPrime103 | exact ecPrime319289

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime1087 : Nat.Prime 1087 := by norm_num

private theorem ecPrime281 : Nat.Prime 281 := by norm_num

private theorem ecPrime5273 : Nat.Prime 5273 := by norm_num

private theorem ecPrime986820859 : Nat.Prime 986820859 := by
  refine fastPratt 986820859 2 30 [2, 3, 3, 37, 281, 5273] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime281 | exact ecPrime5273

private theorem ecPrime11172975235202929 : Nat.Prime 11172975235202929 := by
  refine fastPratt 11172975235202929 17 54 [2, 2, 2, 2, 3, 7, 31, 1087, 986820859] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime31 | exact ecPrime1087 | exact ecPrime986820859

private theorem ecPrime12672456990874219596728090758867125686390950199 : Nat.Prime 12672456990874219596728090758867125686390950199 := by
  refine partialOrder 12672456990874219596728090758867125686390950199 9908762577509198347365673550458081724948580592 346792734788097571681498947838 99 [2, 11, 1410842304301, 11172975235202929] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime1410842304301 | exact ecPrime11172975235202929

private theorem ecPrime207217364143475761068321815733163725377786868034329579650239 : Nat.Prime 207217364143475761068321815733163725377786868034329579650239 := by
  refine fastPratt 207217364143475761068321815733163725377786868034329579650239 15 198 [2, 3, 13, 47, 4460390257, 12672456990874219596728090758867125686390950199] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime47 | exact ecPrime4460390257 | exact ecPrime12672456990874219596728090758867125686390950199

public theorem primeLeaf : Nat.Prime 207217364143475761068321815733163725377786868034329579650239 := ecPrime207217364143475761068321815733163725377786868034329579650239

end TailCertificate.DNew.P3183F5

public theorem TailCertificate.DNew.prime_207217364143475761068321815733163725377786868034329579650239 : Nat.Prime 207217364143475761068321815733163725377786868034329579650239 := TailCertificate.DNew.P3183F5.primeLeaf

#print axioms TailCertificate.DNew.prime_207217364143475761068321815733163725377786868034329579650239

