module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0952F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime40289 : Nat.Prime 40289 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1481 : Nat.Prime 1481 := by norm_num

private theorem ecPrime3089 : Nat.Prime 3089 := by norm_num

private theorem ecPrime356835103 : Nat.Prime 356835103 := by
  refine fastPratt 356835103 3 29 [2, 3, 13, 1481, 3089] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime1481 | exact ecPrime3089

private theorem ecPrime4830513900161713 : Nat.Prime 4830513900161713 := by
  refine fastPratt 4830513900161713 5 53 [2, 2, 2, 2, 3, 7, 40289, 356835103] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime40289 | exact ecPrime356835103

public theorem primeLeaf : Nat.Prime 4830513900161713 := ecPrime4830513900161713

end TailCertificate.DNew.P0952F0

public theorem TailCertificate.DNew.prime_4830513900161713 : Nat.Prime 4830513900161713 := TailCertificate.DNew.P0952F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4830513900161713


namespace TailCertificate.DNew.P0952F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1459 : Nat.Prime 1459 := by norm_num

private theorem ecPrime2783773 : Nat.Prime 2783773 := by
  refine fastPratt 2783773 6 22 [2, 2, 3, 3, 53, 1459] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime53 | exact ecPrime1459

private theorem ecPrime44540369 : Nat.Prime 44540369 := by
  refine fastPratt 44540369 3 26 [2, 2, 2, 2, 2783773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2783773

private theorem ecPrime146924037959655501833 : Nat.Prime 146924037959655501833 := by
  refine partialOrder 146924037959655501833 18980189420002563416 132195815192 37 [2, 2, 2, 7, 53, 44540369] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime53 | exact ecPrime44540369

public theorem primeLeaf : Nat.Prime 146924037959655501833 := ecPrime146924037959655501833

end TailCertificate.DNew.P0952F1

public theorem TailCertificate.DNew.prime_146924037959655501833 : Nat.Prime 146924037959655501833 := TailCertificate.DNew.P0952F1.primeLeaf

#print axioms TailCertificate.DNew.prime_146924037959655501833


namespace TailCertificate.DNew.P0952F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime546361 : Nat.Prime 546361 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime10631 : Nat.Prime 10631 := by norm_num

private theorem ecPrime29851849 : Nat.Prime 29851849 := by
  refine fastPratt 29851849 7 25 [2, 2, 2, 3, 3, 3, 13, 10631] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime10631

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime17417 : Nat.Prime 17417 := by norm_num

private theorem ecPrime94403031223 : Nat.Prime 94403031223 := by
  refine fastPratt 94403031223 3 37 [2, 3, 67, 97, 139, 17417] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime67 | exact ecPrime97 | exact ecPrime139 | exact ecPrime17417

private theorem ecPrime377612124893 : Nat.Prime 377612124893 := by
  refine fastPratt 377612124893 2 39 [2, 2, 94403031223] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime94403031223

private theorem ecPrime15944407898321940043546249993967593651905957564579659815032876977582383 : Nat.Prime 15944407898321940043546249993967593651905957564579659815032876977582383 := by
  refine blsCheck 15944407898321940043546249993967593651905957564579659815032876977582383 324520689134768573526238393664257716385222677026930843355057903172007 90571470686817575531159305962 32817768065541668052281368793 1943683538589 32817768065541668052281368792 97 [2, 3, 3, 19, 43, 546361, 29851849, 377612124893] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime43 | exact ecPrime546361 | exact ecPrime29851849 | exact ecPrime377612124893

public theorem primeLeaf : Nat.Prime 15944407898321940043546249993967593651905957564579659815032876977582383 := ecPrime15944407898321940043546249993967593651905957564579659815032876977582383

end TailCertificate.DNew.P0952F2

public theorem TailCertificate.DNew.prime_15944407898321940043546249993967593651905957564579659815032876977582383 : Nat.Prime 15944407898321940043546249993967593651905957564579659815032876977582383 := TailCertificate.DNew.P0952F2.primeLeaf

#print axioms TailCertificate.DNew.prime_15944407898321940043546249993967593651905957564579659815032876977582383

