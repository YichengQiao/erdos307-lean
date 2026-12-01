module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2617F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime106303 : Nat.Prime 106303 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime12321766981 : Nat.Prime 12321766981 := by
  refine fastPratt 12321766981 2 34 [2, 2, 3, 3, 3, 3, 3, 5, 61, 89, 467] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime61 | exact ecPrime89 | exact ecPrime467

private theorem ecPrime123217669811 : Nat.Prime 123217669811 := by
  refine fastPratt 123217669811 2 37 [2, 5, 12321766981] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime12321766981

private theorem ecPrime6027381194070566462588670482354276357 : Nat.Prime 6027381194070566462588670482354276357 := by
  refine blsCheck 6027381194070566462588670482354276357 5117361683814076399816260401227217691 52393631815674932 36317709586031593 2195 36317709586031592 56 [2, 2, 106303, 123217669811] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime106303 | exact ecPrime123217669811

private theorem ecPrime2169857229865403926531921373647539488521 : Nat.Prime 2169857229865403926531921373647539488521 := by
  refine fastPratt 2169857229865403926531921373647539488521 7 131 [2, 2, 2, 3, 3, 5, 6027381194070566462588670482354276357] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime6027381194070566462588670482354276357

public theorem primeLeaf : Nat.Prime 2169857229865403926531921373647539488521 := ecPrime2169857229865403926531921373647539488521

end TailCertificate.DNew.P2617F0

public theorem TailCertificate.DNew.prime_2169857229865403926531921373647539488521 : Nat.Prime 2169857229865403926531921373647539488521 := TailCertificate.DNew.P2617F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2169857229865403926531921373647539488521


namespace TailCertificate.DNew.P2617F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime4967 : Nat.Prime 4967 := by norm_num

private theorem ecPrime296033201 : Nat.Prime 296033201 := by
  refine fastPratt 296033201 3 29 [2, 2, 2, 2, 5, 5, 149, 4967] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime149 | exact ecPrime4967

private theorem ecPrime49733577769 : Nat.Prime 49733577769 := by
  refine fastPratt 49733577769 17 36 [2, 2, 2, 3, 7, 296033201] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime296033201

private theorem ecPrime596802933229 : Nat.Prime 596802933229 := by
  refine fastPratt 596802933229 2 40 [2, 2, 3, 49733577769] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime49733577769

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime1059769 : Nat.Prime 1059769 := by
  refine fastPratt 1059769 17 21 [2, 2, 2, 3, 3, 41, 359] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime359

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime35537 : Nat.Prime 35537 := by norm_num

private theorem ecPrime12011507 : Nat.Prime 12011507 := by
  refine fastPratt 12011507 2 24 [2, 13, 13, 35537] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime35537

private theorem ecPrime72069043 : Nat.Prime 72069043 := by
  refine fastPratt 72069043 3 27 [2, 3, 12011507] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime12011507

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime1259 : Nat.Prime 1259 := by norm_num

private theorem ecPrime5816581 : Nat.Prime 5816581 := by
  refine fastPratt 5816581 2 23 [2, 2, 3, 5, 7, 11, 1259] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime1259

private theorem ecPrime348994861 : Nat.Prime 348994861 := by
  refine fastPratt 348994861 2 29 [2, 2, 3, 5, 5816581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime5816581

private theorem ecPrime12688987562840340168003104310680442099779163081966437935903 : Nat.Prime 12688987562840340168003104310680442099779163081966437935903 := by
  refine blsCheck 12688987562840340168003104310680442099779163081966437935903 1583186496520394232342565961543629720268430770512404092136 30866512157421545464263546 28164112949586710122795409 13318393 28164112949586710122795408 85 [2, 3, 193, 1059769, 72069043, 348994861] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime193 | exact ecPrime1059769 | exact ecPrime72069043 | exact ecPrime348994861

private theorem ecPrime30291299988837659899489613216766967832122817681809271653918762763283149 : Nat.Prime 30291299988837659899489613216766967832122817681809271653918762763283149 := by
  refine fastPratt 30291299988837659899489613216766967832122817681809271653918762763283149 2 235 [2, 2, 596802933229, 12688987562840340168003104310680442099779163081966437935903] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime596802933229 | exact ecPrime12688987562840340168003104310680442099779163081966437935903

public theorem primeLeaf : Nat.Prime 30291299988837659899489613216766967832122817681809271653918762763283149 := ecPrime30291299988837659899489613216766967832122817681809271653918762763283149

end TailCertificate.DNew.P2617F1

public theorem TailCertificate.DNew.prime_30291299988837659899489613216766967832122817681809271653918762763283149 : Nat.Prime 30291299988837659899489613216766967832122817681809271653918762763283149 := TailCertificate.DNew.P2617F1.primeLeaf

#print axioms TailCertificate.DNew.prime_30291299988837659899489613216766967832122817681809271653918762763283149

