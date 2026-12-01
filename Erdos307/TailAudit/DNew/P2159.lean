module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2159F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime607 : Nat.Prime 607 := by norm_num

private theorem ecPrime4649 : Nat.Prime 4649 := by norm_num

private theorem ecPrime84701 : Nat.Prime 84701 := by norm_num

private theorem ecPrime1575099797 : Nat.Prime 1575099797 := by
  refine fastPratt 1575099797 2 31 [2, 2, 4649, 84701] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4649 | exact ecPrime84701

private theorem ecPrime47804278838951 : Nat.Prime 47804278838951 := by
  refine fastPratt 47804278838951 13 46 [2, 5, 5, 607, 1575099797] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime607 | exact ecPrime1575099797

public theorem primeLeaf : Nat.Prime 47804278838951 := ecPrime47804278838951

end TailCertificate.DNew.P2159F0

public theorem TailCertificate.DNew.prime_47804278838951 : Nat.Prime 47804278838951 := TailCertificate.DNew.P2159F0.primeLeaf

#print axioms TailCertificate.DNew.prime_47804278838951


namespace TailCertificate.DNew.P2159F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime2767 : Nat.Prime 2767 := by norm_num

private theorem ecPrime1106801 : Nat.Prime 1106801 := by
  refine fastPratt 1106801 3 21 [2, 2, 2, 2, 5, 5, 2767] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime2767

private theorem ecPrime13281613 : Nat.Prime 13281613 := by
  refine fastPratt 13281613 2 24 [2, 2, 3, 1106801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1106801

private theorem ecPrime54507739753 : Nat.Prime 54507739753 := by
  refine fastPratt 54507739753 5 36 [2, 2, 2, 3, 3, 3, 19, 13281613] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime13281613

private theorem ecPrime545077397531 : Nat.Prime 545077397531 := by
  refine fastPratt 545077397531 2 39 [2, 5, 54507739753] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime54507739753

private theorem ecPrime10624349930260405013 : Nat.Prime 10624349930260405013 := by
  refine fastPratt 10624349930260405013 2 64 [2, 2, 17, 37, 61, 127, 545077397531] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime37 | exact ecPrime61 | exact ecPrime127 | exact ecPrime545077397531

public theorem primeLeaf : Nat.Prime 10624349930260405013 := ecPrime10624349930260405013

end TailCertificate.DNew.P2159F1

public theorem TailCertificate.DNew.prime_10624349930260405013 : Nat.Prime 10624349930260405013 := TailCertificate.DNew.P2159F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10624349930260405013


namespace TailCertificate.DNew.P2159F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime24043 : Nat.Prime 24043 := by norm_num

private theorem ecPrime510961837 : Nat.Prime 510961837 := by
  refine fastPratt 510961837 2 29 [2, 2, 3, 7, 11, 23, 24043] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime23 | exact ecPrime24043

private theorem ecPrime8175389393 : Nat.Prime 8175389393 := by
  refine fastPratt 8175389393 3 33 [2, 2, 2, 2, 510961837] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime510961837

private theorem ecPrime4394513506789782220243212872263 : Nat.Prime 4394513506789782220243212872263 := by
  refine blsCheck 4394513506789782220243212872263 1979382612125642441427724092637 147157009074 38927165573 202931235 38927165572 38 [2, 3, 3, 8175389393] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime8175389393

public theorem primeLeaf : Nat.Prime 4394513506789782220243212872263 := ecPrime4394513506789782220243212872263

end TailCertificate.DNew.P2159F2

public theorem TailCertificate.DNew.prime_4394513506789782220243212872263 : Nat.Prime 4394513506789782220243212872263 := TailCertificate.DNew.P2159F2.primeLeaf

#print axioms TailCertificate.DNew.prime_4394513506789782220243212872263


namespace TailCertificate.DNew.P2159F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime1597 : Nat.Prime 1597 := by norm_num

private theorem ecPrime8026266481 : Nat.Prime 8026266481 := by
  refine fastPratt 8026266481 17 33 [2, 2, 2, 2, 3, 5, 43, 487, 1597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime43 | exact ecPrime487 | exact ecPrime1597

private theorem ecPrime48157598887 : Nat.Prime 48157598887 := by
  refine fastPratt 48157598887 3 36 [2, 3, 8026266481] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime8026266481

private theorem ecPrime93907317829651 : Nat.Prime 93907317829651 := by
  refine fastPratt 93907317829651 2 47 [2, 3, 5, 5, 13, 48157598887] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime48157598887

private theorem ecPrime2629404899230229 : Nat.Prime 2629404899230229 := by
  refine fastPratt 2629404899230229 2 52 [2, 2, 7, 93907317829651] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime93907317829651

private theorem ecPrime30073847228455568859649242659034318320921860733 : Nat.Prime 30073847228455568859649242659034318320921860733 := by
  refine blsCheck 30073847228455568859649242659034318320921860733 20220858310523976174008997402630066998117850346 1020209100901328852 331553874667394587 28894195202 331553874667394586 60 [2, 2, 97, 2629404899230229] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime97 | exact ecPrime2629404899230229

public theorem primeLeaf : Nat.Prime 30073847228455568859649242659034318320921860733 := ecPrime30073847228455568859649242659034318320921860733

end TailCertificate.DNew.P2159F3

public theorem TailCertificate.DNew.prime_30073847228455568859649242659034318320921860733 : Nat.Prime 30073847228455568859649242659034318320921860733 := TailCertificate.DNew.P2159F3.primeLeaf

#print axioms TailCertificate.DNew.prime_30073847228455568859649242659034318320921860733

