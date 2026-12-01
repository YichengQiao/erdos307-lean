module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0435F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime337 : Nat.Prime 337 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime32299 : Nat.Prime 32299 := by norm_num

private theorem ecPrime9302113 : Nat.Prime 9302113 := by
  refine fastPratt 9302113 5 24 [2, 2, 2, 2, 2, 3, 3, 32299] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime32299

private theorem ecPrime15404299129 : Nat.Prime 15404299129 := by
  refine fastPratt 15404299129 11 34 [2, 2, 2, 3, 3, 23, 9302113] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime9302113

private theorem ecPrime62294985677677 : Nat.Prime 62294985677677 := by
  refine fastPratt 62294985677677 2 46 [2, 2, 3, 337, 15404299129] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime337 | exact ecPrime15404299129

private theorem ecPrime398687908337132801 : Nat.Prime 398687908337132801 := by
  refine fastPratt 398687908337132801 3 59 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 62294985677677] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime62294985677677

public theorem primeLeaf : Nat.Prime 398687908337132801 := ecPrime398687908337132801

end TailCertificate.DNew.P0435F0

public theorem TailCertificate.DNew.prime_398687908337132801 : Nat.Prime 398687908337132801 := TailCertificate.DNew.P0435F0.primeLeaf

#print axioms TailCertificate.DNew.prime_398687908337132801


namespace TailCertificate.DNew.P0435F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime916073 : Nat.Prime 916073 := by norm_num

private theorem ecPrime687054751 : Nat.Prime 687054751 := by
  refine fastPratt 687054751 3 30 [2, 3, 5, 5, 5, 916073] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime916073

private theorem ecPrime266980716290413447130339 : Nat.Prime 266980716290413447130339 := by
  refine blsCheck 266980716290413447130339 4390850266540622302081 39849175558 5118678667 168 5118678666 36 [2, 29, 687054751] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime687054751

public theorem primeLeaf : Nat.Prime 266980716290413447130339 := ecPrime266980716290413447130339

end TailCertificate.DNew.P0435F1

public theorem TailCertificate.DNew.prime_266980716290413447130339 : Nat.Prime 266980716290413447130339 := TailCertificate.DNew.P0435F1.primeLeaf

#print axioms TailCertificate.DNew.prime_266980716290413447130339


namespace TailCertificate.DNew.P0435F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime152203 : Nat.Prime 152203 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime267497 : Nat.Prime 267497 := by norm_num

private theorem ecPrime2296729243 : Nat.Prime 2296729243 := by
  refine fastPratt 2296729243 3 32 [2, 3, 3, 3, 3, 53, 267497] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime53 | exact ecPrime267497

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime12569 : Nat.Prime 12569 := by norm_num

private theorem ecPrime2579 : Nat.Prime 2579 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime15541 : Nat.Prime 15541 := by norm_num

private theorem ecPrime1025707 : Nat.Prime 1025707 := by
  refine fastPratt 1025707 2 20 [2, 3, 11, 15541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime15541

private theorem ecPrime139496153 : Nat.Prime 139496153 := by
  refine fastPratt 139496153 3 28 [2, 2, 2, 17, 1025707] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime1025707

private theorem ecPrime12951380829133 : Nat.Prime 12951380829133 := by
  refine fastPratt 12951380829133 2 44 [2, 2, 3, 3, 2579, 139496153] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2579 | exact ecPrime139496153

private theorem ecPrime105810838666892240051 : Nat.Prime 105810838666892240051 := by
  refine fastPratt 105810838666892240051 6 67 [2, 5, 5, 13, 12569, 12951380829133] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime12569 | exact ecPrime12951380829133

private theorem ecPrime63801945006946653978231336721063390195930657052891 : Nat.Prime 63801945006946653978231336721063390195930657052891 := by
  refine blsCheck 63801945006946653978231336721063390195930657052891 30326581612724629437015843653289974879081151207003 1058108386668922400510 719167998175667905219 56986712 719167998175667905218 70 [2, 5, 105810838666892240051] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime105810838666892240051

private theorem ecPrime458642743232611871628538199672745019143558715497628395458458358350397 : Nat.Prime 458642743232611871628538199672745019143558715497628395458458358350397 := by
  refine fastPratt 458642743232611871628538199672745019143558715497628395458458358350397 2 229 [2, 2, 53, 97, 152203, 2296729243, 63801945006946653978231336721063390195930657052891] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime97 | exact ecPrime152203 | exact ecPrime2296729243 | exact ecPrime63801945006946653978231336721063390195930657052891

public theorem primeLeaf : Nat.Prime 458642743232611871628538199672745019143558715497628395458458358350397 := ecPrime458642743232611871628538199672745019143558715497628395458458358350397

end TailCertificate.DNew.P0435F2

public theorem TailCertificate.DNew.prime_458642743232611871628538199672745019143558715497628395458458358350397 : Nat.Prime 458642743232611871628538199672745019143558715497628395458458358350397 := TailCertificate.DNew.P0435F2.primeLeaf

#print axioms TailCertificate.DNew.prime_458642743232611871628538199672745019143558715497628395458458358350397

