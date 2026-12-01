module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3511F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime4339 : Nat.Prime 4339 := by norm_num

private theorem ecPrime25875117648091324387 : Nat.Prime 25875117648091324387 := by
  refine blsCheck 25875117648091324387 23028738748415363932 15386094 5556625 109301 5556624 24 [2, 3, 3, 197, 4339] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime197 | exact ecPrime4339

private theorem ecPrime298081355306012056938241 : Nat.Prime 298081355306012056938241 := by
  refine fastPratt 298081355306012056938241 14 78 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 25875117648091324387] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime25875117648091324387

public theorem primeLeaf : Nat.Prime 298081355306012056938241 := ecPrime298081355306012056938241

end TailCertificate.DNew.P3511F0

public theorem TailCertificate.DNew.prime_298081355306012056938241 : Nat.Prime 298081355306012056938241 := TailCertificate.DNew.P3511F0.primeLeaf

#print axioms TailCertificate.DNew.prime_298081355306012056938241


namespace TailCertificate.DNew.P3511F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime14489 : Nat.Prime 14489 := by norm_num

private theorem ecPrime2434153 : Nat.Prime 2434153 := by
  refine fastPratt 2434153 5 22 [2, 2, 2, 3, 7, 14489] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime14489

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime358667 : Nat.Prime 358667 := by norm_num

private theorem ecPrime190093511 : Nat.Prime 190093511 := by
  refine fastPratt 190093511 11 28 [2, 5, 53, 358667] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime53 | exact ecPrime358667

private theorem ecPrime10812274151556633516441835544655403 : Nat.Prime 10812274151556633516441835544655403 := by
  refine partialOrder 10812274151556633516441835544655403 6771094726186975470746648337786214 1102191155773377906 60 [2, 3, 397, 2434153, 190093511] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime397 | exact ecPrime2434153 | exact ecPrime190093511

public theorem primeLeaf : Nat.Prime 10812274151556633516441835544655403 := ecPrime10812274151556633516441835544655403

end TailCertificate.DNew.P3511F1

public theorem TailCertificate.DNew.prime_10812274151556633516441835544655403 : Nat.Prime 10812274151556633516441835544655403 := TailCertificate.DNew.P3511F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10812274151556633516441835544655403


namespace TailCertificate.DNew.P3511F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime773 : Nat.Prime 773 := by norm_num

private theorem ecPrime6577 : Nat.Prime 6577 := by norm_num

private theorem ecPrime7043 : Nat.Prime 7043 := by norm_num

private theorem ecPrime69941 : Nat.Prime 69941 := by norm_num

private theorem ecPrime75130817831271691 : Nat.Prime 75130817831271691 := by
  refine fastPratt 75130817831271691 2 57 [2, 3, 5, 773, 6577, 7043, 69941] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime773 | exact ecPrime6577 | exact ecPrime7043 | exact ecPrime69941

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime1453 : Nat.Prime 1453 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime15683 : Nat.Prime 15683 := by norm_num

private theorem ecPrime326537 : Nat.Prime 326537 := by norm_num

private theorem ecPrime2612297 : Nat.Prime 2612297 := by
  refine fastPratt 2612297 3 22 [2, 2, 2, 326537] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime326537

private theorem ecPrime2703931154167 : Nat.Prime 2703931154167 := by
  refine fastPratt 2703931154167 5 42 [2, 3, 11, 15683, 2612297] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime15683 | exact ecPrime2612297

private theorem ecPrime1341149852466833 : Nat.Prime 1341149852466833 := by
  refine fastPratt 1341149852466833 3 51 [2, 2, 2, 2, 31, 2703931154167] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime2703931154167

private theorem ecPrime700677354365387385356251445061756465463 : Nat.Prime 700677354365387385356251445061756465463 := by
  refine partialOrder 700677354365387385356251445061756465463 100477324880524791279850291259845752072 268919321517534552162 68 [2, 3, 23, 1453, 1341149852466833] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime1453 | exact ecPrime1341149852466833

private theorem ecPrime210569850677293279968123243280320619451789478986444431733 : Nat.Prime 210569850677293279968123243280320619451789478986444431733 := by
  refine fastPratt 210569850677293279968123243280320619451789478986444431733 2 188 [2, 2, 75130817831271691, 700677354365387385356251445061756465463] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime75130817831271691 | exact ecPrime700677354365387385356251445061756465463

public theorem primeLeaf : Nat.Prime 210569850677293279968123243280320619451789478986444431733 := ecPrime210569850677293279968123243280320619451789478986444431733

end TailCertificate.DNew.P3511F2

public theorem TailCertificate.DNew.prime_210569850677293279968123243280320619451789478986444431733 : Nat.Prime 210569850677293279968123243280320619451789478986444431733 := TailCertificate.DNew.P3511F2.primeLeaf

#print axioms TailCertificate.DNew.prime_210569850677293279968123243280320619451789478986444431733

