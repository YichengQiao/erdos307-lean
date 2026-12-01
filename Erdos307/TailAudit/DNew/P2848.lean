module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2848F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime36559 : Nat.Prime 36559 := by norm_num

private theorem ecPrime67901 : Nat.Prime 67901 := by norm_num

private theorem ecPrime235164245785523207901091539955261 : Nat.Prime 235164245785523207901091539955261 := by
  refine blsCheck 235164245785523207901091539955261 165693100354305044870539190407356 4055882069833740 1198687387904989 14 1198687387904988 52 [2, 2, 3, 3, 5, 29, 313, 36559, 67901] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime29 | exact ecPrime313 | exact ecPrime36559 | exact ecPrime67901

private theorem ecPrime27749381002691738532328801714720799 : Nat.Prime 27749381002691738532328801714720799 := by
  refine fastPratt 27749381002691738532328801714720799 17 115 [2, 59, 235164245785523207901091539955261] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime235164245785523207901091539955261

public theorem primeLeaf : Nat.Prime 27749381002691738532328801714720799 := ecPrime27749381002691738532328801714720799

end TailCertificate.DNew.P2848F0

public theorem TailCertificate.DNew.prime_27749381002691738532328801714720799 : Nat.Prime 27749381002691738532328801714720799 := TailCertificate.DNew.P2848F0.primeLeaf

#print axioms TailCertificate.DNew.prime_27749381002691738532328801714720799


namespace TailCertificate.DNew.P2848F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime383 : Nat.Prime 383 := by norm_num

private theorem ecPrime4483 : Nat.Prime 4483 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime332203 : Nat.Prime 332203 := by norm_num

private theorem ecPrime1993219 : Nat.Prime 1993219 := by
  refine fastPratt 1993219 2 21 [2, 3, 332203] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime332203

private theorem ecPrime563 : Nat.Prime 563 := by norm_num

private theorem ecPrime683 : Nat.Prime 683 := by norm_num

private theorem ecPrime4614349 : Nat.Prime 4614349 := by
  refine fastPratt 4614349 2 23 [2, 2, 3, 563, 683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime563 | exact ecPrime683

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime44269 : Nat.Prime 44269 := by norm_num

private theorem ecPrime164326529 : Nat.Prime 164326529 := by
  refine fastPratt 164326529 3 28 [2, 2, 2, 2, 2, 2, 2, 29, 44269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime44269

private theorem ecPrime31550693569 : Nat.Prime 31550693569 := by
  refine fastPratt 31550693569 7 35 [2, 2, 2, 2, 2, 2, 3, 164326529] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime164326529

private theorem ecPrime485413451004111416964066584994785078496014570497745888563 : Nat.Prime 485413451004111416964066584994785078496014570497745888563 := by
  refine blsCheck 485413451004111416964066584994785078496014570497745888563 321972508706967732799355056945732643638541078959814344928 273353897508883366732203138 62351683911230659619170201 6496 62351683911230659619170200 88 [2, 3, 157, 1993219, 4614349, 31550693569] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime157 | exact ecPrime1993219 | exact ecPrime4614349 | exact ecPrime31550693569

private theorem ecPrime1233385096002542682918328929546909426810209438119440537266172449 : Nat.Prime 1233385096002542682918328929546909426810209438119440537266172449 := by
  refine fastPratt 1233385096002542682918328929546909426810209438119440537266172449 3 210 [2, 2, 2, 2, 2, 271, 293, 485413451004111416964066584994785078496014570497745888563] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime271 | exact ecPrime293 | exact ecPrime485413451004111416964066584994785078496014570497745888563

private theorem ecPrime1444277294253411255366058413222224196423674460590031380452553769918593603 : Nat.Prime 1444277294253411255366058413222224196423674460590031380452553769918593603 := by
  refine fastPratt 1444277294253411255366058413222224196423674460590031380452553769918593603 2 240 [2, 11, 31, 383, 4483, 1233385096002542682918328929546909426810209438119440537266172449] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime31 | exact ecPrime383 | exact ecPrime4483 | exact ecPrime1233385096002542682918328929546909426810209438119440537266172449

public theorem primeLeaf : Nat.Prime 1444277294253411255366058413222224196423674460590031380452553769918593603 := ecPrime1444277294253411255366058413222224196423674460590031380452553769918593603

end TailCertificate.DNew.P2848F1

public theorem TailCertificate.DNew.prime_1444277294253411255366058413222224196423674460590031380452553769918593603 : Nat.Prime 1444277294253411255366058413222224196423674460590031380452553769918593603 := TailCertificate.DNew.P2848F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1444277294253411255366058413222224196423674460590031380452553769918593603

