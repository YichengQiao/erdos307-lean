module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0625F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime30226625875394978647 : Nat.Prime 30226625875394978647 := by
  refine blsCheck 30226625875394978647 26264099172492453393 4624926 1941323 1413123 1941321 23 [2, 3, 37, 83, 251] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime83 | exact ecPrime251

public theorem primeLeaf : Nat.Prime 30226625875394978647 := ecPrime30226625875394978647

end TailCertificate.DNew.P0625F0

public theorem TailCertificate.DNew.prime_30226625875394978647 : Nat.Prime 30226625875394978647 := TailCertificate.DNew.P0625F0.primeLeaf

#print axioms TailCertificate.DNew.prime_30226625875394978647


namespace TailCertificate.DNew.P0625F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime907 : Nat.Prime 907 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime5335133 : Nat.Prime 5335133 := by
  refine fastPratt 5335133 2 23 [2, 2, 11, 11, 73, 151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime73 | exact ecPrime151

private theorem ecPrime160814031521611708231640073671 : Nat.Prime 160814031521611708231640073671 := by
  refine blsCheck 160814031521611708231640073671 114787191631592209145298597363 338727594170 267818655201 1401595 267818655200 39 [2, 5, 7, 907, 5335133] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime907 | exact ecPrime5335133

public theorem primeLeaf : Nat.Prime 160814031521611708231640073671 := ecPrime160814031521611708231640073671

end TailCertificate.DNew.P0625F1

public theorem TailCertificate.DNew.prime_160814031521611708231640073671 : Nat.Prime 160814031521611708231640073671 := TailCertificate.DNew.P0625F1.primeLeaf

#print axioms TailCertificate.DNew.prime_160814031521611708231640073671


namespace TailCertificate.DNew.P0625F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime2063 : Nat.Prime 2063 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime65657 : Nat.Prime 65657 := by norm_num

private theorem ecPrime1313141 : Nat.Prime 1313141 := by
  refine fastPratt 1313141 2 21 [2, 2, 5, 65657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime65657

private theorem ecPrime384679403387 : Nat.Prime 384679403387 := by
  refine fastPratt 384679403387 2 39 [2, 71, 2063, 1313141] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime71 | exact ecPrime2063 | exact ecPrime1313141

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime419 : Nat.Prime 419 := by norm_num

private theorem ecPrime2417 : Nat.Prime 2417 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime2339 : Nat.Prime 2339 := by norm_num

private theorem ecPrime62568251 : Nat.Prime 62568251 := by
  refine fastPratt 62568251 2 26 [2, 5, 5, 5, 107, 2339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime107 | exact ecPrime2339

private theorem ecPrime5444188656013 : Nat.Prime 5444188656013 := by
  refine fastPratt 5444188656013 2 43 [2, 2, 3, 3, 2417, 62568251] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2417 | exact ecPrime62568251

private theorem ecPrime2983698481305236677 : Nat.Prime 2983698481305236677 := by
  refine fastPratt 2983698481305236677 2 62 [2, 2, 3, 109, 419, 5444188656013] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime109 | exact ecPrime419 | exact ecPrime5444188656013

private theorem ecPrime1739882844971264637102830823991644261798310535849594879881267 : Nat.Prime 1739882844971264637102830823991644261798310535849594879881267 := by
  refine partialOrder 1739882844971264637102830823991644261798310535849594879881267 1273835309854890185847713135370840012744034093406552841115495 6886604110051178507683142549994 103 [2, 3, 384679403387, 2983698481305236677] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime384679403387 | exact ecPrime2983698481305236677

public theorem primeLeaf : Nat.Prime 1739882844971264637102830823991644261798310535849594879881267 := ecPrime1739882844971264637102830823991644261798310535849594879881267

end TailCertificate.DNew.P0625F2

public theorem TailCertificate.DNew.prime_1739882844971264637102830823991644261798310535849594879881267 : Nat.Prime 1739882844971264637102830823991644261798310535849594879881267 := TailCertificate.DNew.P0625F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1739882844971264637102830823991644261798310535849594879881267

