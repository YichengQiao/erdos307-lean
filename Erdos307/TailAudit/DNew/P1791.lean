module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1791F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime210019 : Nat.Prime 210019 := by norm_num

public theorem primeLeaf : Nat.Prime 210019 := ecPrime210019

end TailCertificate.DNew.P1791F0

public theorem TailCertificate.DNew.prime_210019 : Nat.Prime 210019 := TailCertificate.DNew.P1791F0.primeLeaf

#print axioms TailCertificate.DNew.prime_210019


namespace TailCertificate.DNew.P1791F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime1493 : Nat.Prime 1493 := by norm_num

private theorem ecPrime1777 : Nat.Prime 1777 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime25523 : Nat.Prime 25523 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime214309 : Nat.Prime 214309 := by norm_num

private theorem ecPrime4061584169 : Nat.Prime 4061584169 := by
  refine fastPratt 4061584169 3 32 [2, 2, 2, 23, 103, 214309] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime103 | exact ecPrime214309

private theorem ecPrime243695050141 : Nat.Prime 243695050141 := by
  refine fastPratt 243695050141 14 38 [2, 2, 3, 5, 4061584169] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime4061584169

private theorem ecPrime124396575294974861 : Nat.Prime 124396575294974861 := by
  refine fastPratt 124396575294974861 2 57 [2, 2, 5, 25523, 243695050141] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime25523 | exact ecPrime243695050141

private theorem ecPrime471285271096688335970915989 : Nat.Prime 471285271096688335970915989 := by
  refine fastPratt 471285271096688335970915989 14 89 [2, 2, 3, 7, 17, 1493, 1777, 124396575294974861] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime1493 | exact ecPrime1777 | exact ecPrime124396575294974861

public theorem primeLeaf : Nat.Prime 471285271096688335970915989 := ecPrime471285271096688335970915989

end TailCertificate.DNew.P1791F1

public theorem TailCertificate.DNew.prime_471285271096688335970915989 : Nat.Prime 471285271096688335970915989 := TailCertificate.DNew.P1791F1.primeLeaf

#print axioms TailCertificate.DNew.prime_471285271096688335970915989


namespace TailCertificate.DNew.P1791F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime7673 : Nat.Prime 7673 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime1951 : Nat.Prime 1951 := by norm_num

private theorem ecPrime35573 : Nat.Prime 35573 := by norm_num

private theorem ecPrime45944735027 : Nat.Prime 45944735027 := by
  refine fastPratt 45944735027 2 36 [2, 331, 1951, 35573] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime331 | exact ecPrime1951 | exact ecPrime35573

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime1663 : Nat.Prime 1663 := by norm_num

private theorem ecPrime233557 : Nat.Prime 233557 := by norm_num

private theorem ecPrime957807447607 : Nat.Prime 957807447607 := by
  refine fastPratt 957807447607 6 40 [2, 3, 3, 137, 1663, 233557] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime137 | exact ecPrime1663 | exact ecPrime233557

private theorem ecPrime338538326768239902693020511816954642762177803138684433983047692211027942550119 : Nat.Prime 338538326768239902693020511816954642762177803138684433983047692211027942550119 := by
  refine blsCheck 338538326768239902693020511816954642762177803138684433983047692211027942550119 58432534054002937858294179522255698316349514980554946727869520470207219685810 34441283752047331037113029294 19077393780651325158288151183 285396854168473299581 19077393780651325158288151182 95 [2, 3, 17, 7673, 45944735027, 957807447607] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime7673 | exact ecPrime45944735027 | exact ecPrime957807447607

public theorem primeLeaf : Nat.Prime 338538326768239902693020511816954642762177803138684433983047692211027942550119 := ecPrime338538326768239902693020511816954642762177803138684433983047692211027942550119

end TailCertificate.DNew.P1791F2

public theorem TailCertificate.DNew.prime_338538326768239902693020511816954642762177803138684433983047692211027942550119 : Nat.Prime 338538326768239902693020511816954642762177803138684433983047692211027942550119 := TailCertificate.DNew.P1791F2.primeLeaf

#print axioms TailCertificate.DNew.prime_338538326768239902693020511816954642762177803138684433983047692211027942550119

