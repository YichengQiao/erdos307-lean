module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0729F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17207 : Nat.Prime 17207 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime5471 : Nat.Prime 5471 := by norm_num

private theorem ecPrime7779763 : Nat.Prime 7779763 := by
  refine fastPratt 7779763 2 23 [2, 3, 3, 79, 5471] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime79 | exact ecPrime5471

private theorem ecPrime272518345820422047404019251998050017 : Nat.Prime 272518345820422047404019251998050017 := by
  refine blsCheck 272518345820422047404019251998050017 45773843437035681169710792793208237 4283724222112 1573437291899 14850898712 1573437291898 42 [2, 2, 2, 2, 2, 17207, 7779763] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17207 | exact ecPrime7779763

public theorem primeLeaf : Nat.Prime 272518345820422047404019251998050017 := ecPrime272518345820422047404019251998050017

end TailCertificate.DNew.P0729F0

public theorem TailCertificate.DNew.prime_272518345820422047404019251998050017 : Nat.Prime 272518345820422047404019251998050017 := TailCertificate.DNew.P0729F0.primeLeaf

#print axioms TailCertificate.DNew.prime_272518345820422047404019251998050017


namespace TailCertificate.DNew.P0729F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime283 : Nat.Prime 283 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime12713 : Nat.Prime 12713 := by norm_num

private theorem ecPrime3203677 : Nat.Prime 3203677 := by
  refine fastPratt 3203677 2 22 [2, 2, 3, 3, 7, 12713] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime12713

private theorem ecPrime12814709 : Nat.Prime 12814709 := by
  refine fastPratt 12814709 2 24 [2, 2, 3203677] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3203677

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime3109 : Nat.Prime 3109 := by norm_num

private theorem ecPrime20849 : Nat.Prime 20849 := by norm_num

private theorem ecPrime22557200269 : Nat.Prime 22557200269 := by
  refine fastPratt 22557200269 2 35 [2, 2, 3, 29, 3109, 20849] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime3109 | exact ecPrime20849

private theorem ecPrime406029604843 : Nat.Prime 406029604843 := by
  refine fastPratt 406029604843 2 39 [2, 3, 3, 22557200269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime22557200269

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime641 : Nat.Prime 641 := by norm_num

private theorem ecPrime80953 : Nat.Prime 80953 := by norm_num

private theorem ecPrime20237440471 : Nat.Prime 20237440471 := by
  refine fastPratt 20237440471 33 35 [2, 3, 5, 13, 641, 80953] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime641 | exact ecPrime80953

private theorem ecPrime17903 : Nat.Prime 17903 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime194064631 : Nat.Prime 194064631 := by
  refine fastPratt 194064631 12 28 [2, 3, 5, 37, 359, 487] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime37 | exact ecPrime359 | exact ecPrime487

private theorem ecPrime20846034532759 : Nat.Prime 20846034532759 := by
  refine fastPratt 20846034532759 3 45 [2, 3, 17903, 194064631] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17903 | exact ecPrime194064631

private theorem ecPrime55798344581645153865020884247791519298138694133556399 : Nat.Prime 55798344581645153865020884247791519298138694133556399 := by
  refine partialOrder 55798344581645153865020884247791519298138694133556399 36318230732718856233667642562918159620171791578544364 2708823822499786344204542416154 102 [2, 11, 11, 13, 13, 157, 20237440471, 20846034532759] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime157 | exact ecPrime20237440471 | exact ecPrime20846034532759

private theorem ecPrime2263086785684011497488424228430571355541098556892994981911896718914911623701577 : Nat.Prime 2263086785684011497488424228430571355541098556892994981911896718914911623701577 := by
  refine fastPratt 2263086785684011497488424228430571355541098556892994981911896718914911623701577 3 261 [2, 2, 2, 11, 283, 313, 12814709, 406029604843, 55798344581645153865020884247791519298138694133556399] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime283 | exact ecPrime313 | exact ecPrime12814709 | exact ecPrime406029604843 | exact ecPrime55798344581645153865020884247791519298138694133556399

public theorem primeLeaf : Nat.Prime 2263086785684011497488424228430571355541098556892994981911896718914911623701577 := ecPrime2263086785684011497488424228430571355541098556892994981911896718914911623701577

end TailCertificate.DNew.P0729F1

public theorem TailCertificate.DNew.prime_2263086785684011497488424228430571355541098556892994981911896718914911623701577 : Nat.Prime 2263086785684011497488424228430571355541098556892994981911896718914911623701577 := TailCertificate.DNew.P0729F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2263086785684011497488424228430571355541098556892994981911896718914911623701577

