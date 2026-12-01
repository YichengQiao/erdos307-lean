module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0092F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime7351 : Nat.Prime 7351 := by norm_num

private theorem ecPrime2808083 : Nat.Prime 2808083 := by
  refine fastPratt 2808083 2 22 [2, 191, 7351] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime191 | exact ecPrime7351

public theorem primeLeaf : Nat.Prime 2808083 := ecPrime2808083

end TailCertificate.DNew.P0092F0

public theorem TailCertificate.DNew.prime_2808083 : Nat.Prime 2808083 := TailCertificate.DNew.P0092F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2808083


namespace TailCertificate.DNew.P0092F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime569 : Nat.Prime 569 := by norm_num

private theorem ecPrime827 : Nat.Prime 827 := by norm_num

private theorem ecPrime4799 : Nat.Prime 4799 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime4013 : Nat.Prime 4013 := by norm_num

private theorem ecPrime106114571153 : Nat.Prime 106114571153 := by
  refine fastPratt 106114571153 3 37 [2, 2, 2, 2, 41, 173, 233, 4013] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime173 | exact ecPrime233 | exact ecPrime4013

private theorem ecPrime6676305906538743151326821263 : Nat.Prime 6676305906538743151326821263 := by
  refine fastPratt 6676305906538743151326821263 3 93 [2, 3, 3, 7, 13, 73, 233, 569, 827, 4799, 106114571153] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime73 | exact ecPrime233 | exact ecPrime569 | exact ecPrime827 | exact ecPrime4799 | exact ecPrime106114571153

public theorem primeLeaf : Nat.Prime 6676305906538743151326821263 := ecPrime6676305906538743151326821263

end TailCertificate.DNew.P0092F1

public theorem TailCertificate.DNew.prime_6676305906538743151326821263 : Nat.Prime 6676305906538743151326821263 := TailCertificate.DNew.P0092F1.primeLeaf

#print axioms TailCertificate.DNew.prime_6676305906538743151326821263


namespace TailCertificate.DNew.P0092F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime370511 : Nat.Prime 370511 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime2671 : Nat.Prime 2671 := by norm_num

private theorem ecPrime11549 : Nat.Prime 11549 := by norm_num

private theorem ecPrime45715815679 : Nat.Prime 45715815679 := by
  refine fastPratt 45715815679 3 36 [2, 3, 13, 19, 2671, 11549] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime19 | exact ecPrime2671 | exact ecPrime11549

private theorem ecPrime611238526890108964578571212383 : Nat.Prime 611238526890108964578571212383 := by
  refine partialOrder 611238526890108964578571212383 518801577597702207469131382622 6741408608050703662 63 [2, 199, 370511, 45715815679] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime199 | exact ecPrime370511 | exact ecPrime45715815679

public theorem primeLeaf : Nat.Prime 611238526890108964578571212383 := ecPrime611238526890108964578571212383

end TailCertificate.DNew.P0092F2

public theorem TailCertificate.DNew.prime_611238526890108964578571212383 : Nat.Prime 611238526890108964578571212383 := TailCertificate.DNew.P0092F2.primeLeaf

#print axioms TailCertificate.DNew.prime_611238526890108964578571212383


namespace TailCertificate.DNew.P0092F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime565909 : Nat.Prime 565909 := by norm_num

private theorem ecPrime3368290369 : Nat.Prime 3368290369 := by
  refine fastPratt 3368290369 13 32 [2, 2, 2, 2, 2, 2, 3, 31, 565909] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime565909

private theorem ecPrime4534850063526800464313072069624806622580496949 : Nat.Prime 4534850063526800464313072069624806622580496949 := by
  refine blsCheck 4534850063526800464313072069624806622580496949 2126657782743678544113522555692775215408607815 28379557450332452 15510168310079057 5630561350221 15510168310079056 55 [2, 2, 7, 13, 79, 293, 3368290369] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime79 | exact ecPrime293 | exact ecPrime3368290369

public theorem primeLeaf : Nat.Prime 4534850063526800464313072069624806622580496949 := ecPrime4534850063526800464313072069624806622580496949

end TailCertificate.DNew.P0092F3

public theorem TailCertificate.DNew.prime_4534850063526800464313072069624806622580496949 : Nat.Prime 4534850063526800464313072069624806622580496949 := TailCertificate.DNew.P0092F3.primeLeaf

#print axioms TailCertificate.DNew.prime_4534850063526800464313072069624806622580496949

