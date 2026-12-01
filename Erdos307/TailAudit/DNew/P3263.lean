module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3263F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime28289 : Nat.Prime 28289 := by norm_num

private theorem ecPrime58788785351 : Nat.Prime 58788785351 := by
  refine fastPratt 58788785351 14 36 [2, 5, 5, 89, 467, 28289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime89 | exact ecPrime467 | exact ecPrime28289

private theorem ecPrime232568434848557 : Nat.Prime 232568434848557 := by
  refine fastPratt 232568434848557 2 48 [2, 2, 23, 43, 58788785351] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime43 | exact ecPrime58788785351

private theorem ecPrime43257728881831603 : Nat.Prime 43257728881831603 := by
  refine fastPratt 43257728881831603 2 56 [2, 3, 31, 232568434848557] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime232568434848557

private theorem ecPrime259546373290989619 : Nat.Prime 259546373290989619 := by
  refine fastPratt 259546373290989619 3 58 [2, 3, 43257728881831603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43257728881831603

public theorem primeLeaf : Nat.Prime 259546373290989619 := ecPrime259546373290989619

end TailCertificate.DNew.P3263F0

public theorem TailCertificate.DNew.prime_259546373290989619 : Nat.Prime 259546373290989619 := TailCertificate.DNew.P3263F0.primeLeaf

#print axioms TailCertificate.DNew.prime_259546373290989619


namespace TailCertificate.DNew.P3263F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime1129 : Nat.Prime 1129 := by norm_num

private theorem ecPrime234103 : Nat.Prime 234103 := by norm_num

private theorem ecPrime19540939127536978739365080223960649 : Nat.Prime 19540939127536978739365080223960649 := by
  refine blsCheck 19540939127536978739365080223960649 4099533450239197488859100706370046 281217633368 127892571955 247092938267 127892571951 39 [2, 2, 2, 7, 19, 1129, 234103] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19 | exact ecPrime1129 | exact ecPrime234103

public theorem primeLeaf : Nat.Prime 19540939127536978739365080223960649 := ecPrime19540939127536978739365080223960649

end TailCertificate.DNew.P3263F1

public theorem TailCertificate.DNew.prime_19540939127536978739365080223960649 : Nat.Prime 19540939127536978739365080223960649 := TailCertificate.DNew.P3263F1.primeLeaf

#print axioms TailCertificate.DNew.prime_19540939127536978739365080223960649


namespace TailCertificate.DNew.P3263F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime11867 : Nat.Prime 11867 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime613 : Nat.Prime 613 := by norm_num

private theorem ecPrime5527 : Nat.Prime 5527 := by norm_num

private theorem ecPrime12263 : Nat.Prime 12263 := by norm_num

private theorem ecPrime6065959734299 : Nat.Prime 6065959734299 := by
  refine fastPratt 6065959734299 2 43 [2, 73, 613, 5527, 12263] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime73 | exact ecPrime613 | exact ecPrime5527 | exact ecPrime12263

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime419 : Nat.Prime 419 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime2179 : Nat.Prime 2179 := by norm_num

private theorem ecPrime11177 : Nat.Prime 11177 := by norm_num

private theorem ecPrime33365915711 : Nat.Prime 33365915711 := by
  refine fastPratt 33365915711 7 35 [2, 5, 137, 2179, 11177] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime137 | exact ecPrime2179 | exact ecPrime11177

private theorem ecPrime549136240771639 : Nat.Prime 549136240771639 := by
  refine fastPratt 549136240771639 3 49 [2, 3, 13, 211, 33365915711] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime211 | exact ecPrime33365915711

private theorem ecPrime17659913492143362638652911501145009090703343 : Nat.Prime 17659913492143362638652911501145009090703343 := by
  refine blsCheck 17659913492143362638652911501145009090703343 16200452014116778717137783388289886345892305 725697819721981001114 387050562073005013241 33 387050562073005013240 70 [2, 19, 83, 419, 549136240771639] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime83 | exact ecPrime419 | exact ecPrime549136240771639

private theorem ecPrime129666924183682858129580017969760689559327376966227749484685739 : Nat.Prime 129666924183682858129580017969760689559327376966227749484685739 := by
  refine fastPratt 129666924183682858129580017969760689559327376966227749484685739 2 207 [2, 3, 17, 11867, 6065959734299, 17659913492143362638652911501145009090703343] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime11867 | exact ecPrime6065959734299 | exact ecPrime17659913492143362638652911501145009090703343

public theorem primeLeaf : Nat.Prime 129666924183682858129580017969760689559327376966227749484685739 := ecPrime129666924183682858129580017969760689559327376966227749484685739

end TailCertificate.DNew.P3263F2

public theorem TailCertificate.DNew.prime_129666924183682858129580017969760689559327376966227749484685739 : Nat.Prime 129666924183682858129580017969760689559327376966227749484685739 := TailCertificate.DNew.P3263F2.primeLeaf

#print axioms TailCertificate.DNew.prime_129666924183682858129580017969760689559327376966227749484685739

