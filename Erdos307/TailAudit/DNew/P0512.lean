module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0512F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime3529 : Nat.Prime 3529 := by norm_num

public theorem primeLeaf : Nat.Prime 3529 := ecPrime3529

end TailCertificate.DNew.P0512F0

public theorem TailCertificate.DNew.prime_3529 : Nat.Prime 3529 := TailCertificate.DNew.P0512F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3529


namespace TailCertificate.DNew.P0512F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime141209 : Nat.Prime 141209 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime1246891 : Nat.Prime 1246891 := by
  refine fastPratt 1246891 2 21 [2, 3, 5, 89, 467] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime89 | exact ecPrime467

private theorem ecPrime27838363571628887944561 : Nat.Prime 27838363571628887944561 := by
  refine blsCheck 27838363571628887944561 23251446990892053312512 8678361360 5474979031 369 5474979030 34 [2, 2, 2, 2, 3, 5, 29, 1246891] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime29 | exact ecPrime1246891

private theorem ecPrime6061644376605833489431338971959 : Nat.Prime 6061644376605833489431338971959 := by
  refine fastPratt 6061644376605833489431338971959 3 103 [2, 3, 257, 141209, 27838363571628887944561] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime257 | exact ecPrime141209 | exact ecPrime27838363571628887944561

public theorem primeLeaf : Nat.Prime 6061644376605833489431338971959 := ecPrime6061644376605833489431338971959

end TailCertificate.DNew.P0512F1

public theorem TailCertificate.DNew.prime_6061644376605833489431338971959 : Nat.Prime 6061644376605833489431338971959 := TailCertificate.DNew.P0512F1.primeLeaf

#print axioms TailCertificate.DNew.prime_6061644376605833489431338971959


namespace TailCertificate.DNew.P0512F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime691 : Nat.Prime 691 := by norm_num

private theorem ecPrime249131 : Nat.Prime 249131 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime569 : Nat.Prime 569 := by norm_num

private theorem ecPrime880265761 : Nat.Prime 880265761 := by
  refine fastPratt 880265761 13 30 [2, 2, 2, 2, 2, 3, 5, 11, 293, 569] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime293 | exact ecPrime569

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime3631 : Nat.Prime 3631 := by norm_num

private theorem ecPrime2237 : Nat.Prime 2237 := by norm_num

private theorem ecPrime607 : Nat.Prime 607 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime72823 : Nat.Prime 72823 := by norm_num

private theorem ecPrime16457999 : Nat.Prime 16457999 := by
  refine fastPratt 16457999 17 24 [2, 113, 72823] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime113 | exact ecPrime72823

private theorem ecPrime257567684351 : Nat.Prime 257567684351 := by
  refine fastPratt 257567684351 19 38 [2, 5, 5, 313, 16457999] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime313 | exact ecPrime16457999

private theorem ecPrime1250748675208457 : Nat.Prime 1250748675208457 := by
  refine fastPratt 1250748675208457 3 51 [2, 2, 2, 607, 257567684351] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime607 | exact ecPrime257567684351

private theorem ecPrime117819509770452412245969621225314413308899 : Nat.Prime 117819509770452412245969621225314413308899 := by
  refine blsCheck 117819509770452412245969621225314413308899 57313591351152141349754511295052758273963 5595849572882636618 3216798838057389545 3762 3216798838057389544 63 [2, 2237, 1250748675208457] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2237 | exact ecPrime1250748675208457

private theorem ecPrime56469948476899677570195271696323395783648819509 : Nat.Prime 56469948476899677570195271696323395783648819509 := by
  refine fastPratt 56469948476899677570195271696323395783648819509 2 156 [2, 2, 3, 11, 3631, 117819509770452412245969621225314413308899] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime3631 | exact ecPrime117819509770452412245969621225314413308899

private theorem ecPrime555325473321831429225300301861644274136402491051507 : Nat.Prime 555325473321831429225300301861644274136402491051507 := by
  refine fastPratt 555325473321831429225300301861644274136402491051507 5 169 [2, 3, 11, 149, 56469948476899677570195271696323395783648819509] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime149 | exact ecPrime56469948476899677570195271696323395783648819509

private theorem ecPrime3274880208241525868059176228194364856565976015540169732039861526720924173 : Nat.Prime 3274880208241525868059176228194364856565976015540169732039861526720924173 := by
  refine fastPratt 3274880208241525868059176228194364856565976015540169732039861526720924173 2 241 [2, 2, 3, 3, 23, 47, 691, 249131, 880265761, 555325473321831429225300301861644274136402491051507] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime47 | exact ecPrime691 | exact ecPrime249131 | exact ecPrime880265761 | exact ecPrime555325473321831429225300301861644274136402491051507

public theorem primeLeaf : Nat.Prime 3274880208241525868059176228194364856565976015540169732039861526720924173 := ecPrime3274880208241525868059176228194364856565976015540169732039861526720924173

end TailCertificate.DNew.P0512F2

public theorem TailCertificate.DNew.prime_3274880208241525868059176228194364856565976015540169732039861526720924173 : Nat.Prime 3274880208241525868059176228194364856565976015540169732039861526720924173 := TailCertificate.DNew.P0512F2.primeLeaf

#print axioms TailCertificate.DNew.prime_3274880208241525868059176228194364856565976015540169732039861526720924173

