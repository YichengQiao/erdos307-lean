module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3073F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime58309 : Nat.Prime 58309 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime284311 : Nat.Prime 284311 := by norm_num

private theorem ecPrime5117599 : Nat.Prime 5117599 := by
  refine fastPratt 5117599 3 23 [2, 3, 3, 284311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime284311

private theorem ecPrime358231931 : Nat.Prime 358231931 := by
  refine fastPratt 358231931 2 29 [2, 5, 7, 5117599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime5117599

private theorem ecPrime43762361856264545572902529488659577607 : Nat.Prime 43762361856264545572902529488659577607 := by
  refine blsCheck 43762361856264545572902529488659577607 18348894998471897821621426156837820848 1565232307237056186 1350071079530594309 17 1350071079530594308 61 [2, 3, 3, 23, 181, 58309, 358231931] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime181 | exact ecPrime58309 | exact ecPrime358231931

public theorem primeLeaf : Nat.Prime 43762361856264545572902529488659577607 := ecPrime43762361856264545572902529488659577607

end TailCertificate.DNew.P3073F0

public theorem TailCertificate.DNew.prime_43762361856264545572902529488659577607 : Nat.Prime 43762361856264545572902529488659577607 := TailCertificate.DNew.P3073F0.primeLeaf

#print axioms TailCertificate.DNew.prime_43762361856264545572902529488659577607


namespace TailCertificate.DNew.P3073F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime587 : Nat.Prime 587 := by norm_num

private theorem ecPrime13457 : Nat.Prime 13457 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime521 : Nat.Prime 521 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime2731 : Nat.Prime 2731 := by norm_num

private theorem ecPrime9798829 : Nat.Prime 9798829 := by
  refine fastPratt 9798829 2 24 [2, 2, 3, 13, 23, 2731] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime23 | exact ecPrime2731

private theorem ecPrime4131987556647331 : Nat.Prime 4131987556647331 := by
  refine fastPratt 4131987556647331 2 52 [2, 3, 3, 5, 17, 23, 23, 521, 9798829] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime23 | exact ecPrime521 | exact ecPrime9798829

private theorem ecPrime353170508389578262436502013507988615988386036049880888869168247745641369 : Nat.Prime 353170508389578262436502013507988615988386036049880888869168247745641369 := by
  refine blsCheck 353170508389578262436502013507988615988386036049880888869168247745641369 236211756648739627687228617489014832609840346349650775091190528628520981 783351357473626541465496 609435738571186493028929 575534324547319520155224 609435738571186493028927 80 [2, 2, 2, 3, 587, 13457, 4131987556647331] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime587 | exact ecPrime13457 | exact ecPrime4131987556647331

public theorem primeLeaf : Nat.Prime 353170508389578262436502013507988615988386036049880888869168247745641369 := ecPrime353170508389578262436502013507988615988386036049880888869168247745641369

end TailCertificate.DNew.P3073F1

public theorem TailCertificate.DNew.prime_353170508389578262436502013507988615988386036049880888869168247745641369 : Nat.Prime 353170508389578262436502013507988615988386036049880888869168247745641369 := TailCertificate.DNew.P3073F1.primeLeaf

#print axioms TailCertificate.DNew.prime_353170508389578262436502013507988615988386036049880888869168247745641369

