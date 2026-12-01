module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0613F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime4729 : Nat.Prime 4729 := by norm_num

public theorem primeLeaf : Nat.Prime 4729 := ecPrime4729

end TailCertificate.DNew.P0613F0

public theorem TailCertificate.DNew.prime_4729 : Nat.Prime 4729 := TailCertificate.DNew.P0613F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4729


namespace TailCertificate.DNew.P0613F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime653 : Nat.Prime 653 := by norm_num

private theorem ecPrime20743 : Nat.Prime 20743 := by norm_num

private theorem ecPrime243813223 : Nat.Prime 243813223 := by
  refine fastPratt 243813223 5 28 [2, 3, 3, 653, 20743] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime653 | exact ecPrime20743

public theorem primeLeaf : Nat.Prime 243813223 := ecPrime243813223

end TailCertificate.DNew.P0613F1

public theorem TailCertificate.DNew.prime_243813223 : Nat.Prime 243813223 := TailCertificate.DNew.P0613F1.primeLeaf

#print axioms TailCertificate.DNew.prime_243813223


namespace TailCertificate.DNew.P0613F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime32233 : Nat.Prime 32233 := by norm_num

private theorem ecPrime41902901 : Nat.Prime 41902901 := by
  refine fastPratt 41902901 3 26 [2, 2, 5, 5, 13, 32233] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime32233

private theorem ecPrime3256693465721 : Nat.Prime 3256693465721 := by
  refine fastPratt 3256693465721 6 42 [2, 2, 2, 5, 29, 67, 41902901] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29 | exact ecPrime67 | exact ecPrime41902901

public theorem primeLeaf : Nat.Prime 3256693465721 := ecPrime3256693465721

end TailCertificate.DNew.P0613F2

public theorem TailCertificate.DNew.prime_3256693465721 : Nat.Prime 3256693465721 := TailCertificate.DNew.P0613F2.primeLeaf

#print axioms TailCertificate.DNew.prime_3256693465721


namespace TailCertificate.DNew.P0613F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1231 : Nat.Prime 1231 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime2293 : Nat.Prime 2293 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime4253 : Nat.Prime 4253 := by norm_num

private theorem ecPrime10062599 : Nat.Prime 10062599 := by
  refine fastPratt 10062599 7 24 [2, 7, 13, 13, 4253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime4253

private theorem ecPrime283569058024778293727 : Nat.Prime 283569058024778293727 := by
  refine blsCheck 283569058024778293727 204352540633998381740 140876386 50961023 14288 50961022 28 [2, 7, 10062599] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime10062599

private theorem ecPrime95430753576558153154014870427 : Nat.Prime 95430753576558153154014870427 := by
  refine fastPratt 95430753576558153154014870427 2 97 [2, 3, 61, 401, 2293, 283569058024778293727] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime401 | exact ecPrime2293 | exact ecPrime283569058024778293727

private theorem ecPrime469901030610972346130369221982549 : Nat.Prime 469901030610972346130369221982549 := by
  refine fastPratt 469901030610972346130369221982549 2 109 [2, 2, 1231, 95430753576558153154014870427] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1231 | exact ecPrime95430753576558153154014870427

public theorem primeLeaf : Nat.Prime 469901030610972346130369221982549 := ecPrime469901030610972346130369221982549

end TailCertificate.DNew.P0613F3

public theorem TailCertificate.DNew.prime_469901030610972346130369221982549 : Nat.Prime 469901030610972346130369221982549 := TailCertificate.DNew.P0613F3.primeLeaf

#print axioms TailCertificate.DNew.prime_469901030610972346130369221982549


namespace TailCertificate.DNew.P0613F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime361409 : Nat.Prime 361409 := by norm_num

private theorem ecPrime68699 : Nat.Prime 68699 := by norm_num

private theorem ecPrime2198369 : Nat.Prime 2198369 := by
  refine fastPratt 2198369 3 22 [2, 2, 2, 2, 2, 68699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime68699

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime4339 : Nat.Prime 4339 := by norm_num

private theorem ecPrime5467141 : Nat.Prime 5467141 := by
  refine fastPratt 5467141 6 23 [2, 2, 3, 3, 5, 7, 4339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime4339

private theorem ecPrime403708500591941046048214948813948294261274054048194040639 : Nat.Prime 403708500591941046048214948813948294261274054048194040639 := by
  refine blsCheck 403708500591941046048214948813948294261274054048194040639 124705579682384907150876140391844021074855358116713864010 51802966978056030810286 49635366862674385850191 150438372147 49635366862674385850190 76 [2, 67, 89, 361409, 2198369, 5467141] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime89 | exact ecPrime361409 | exact ecPrime2198369 | exact ecPrime5467141

public theorem primeLeaf : Nat.Prime 403708500591941046048214948813948294261274054048194040639 := ecPrime403708500591941046048214948813948294261274054048194040639

end TailCertificate.DNew.P0613F4

public theorem TailCertificate.DNew.prime_403708500591941046048214948813948294261274054048194040639 : Nat.Prime 403708500591941046048214948813948294261274054048194040639 := TailCertificate.DNew.P0613F4.primeLeaf

#print axioms TailCertificate.DNew.prime_403708500591941046048214948813948294261274054048194040639

