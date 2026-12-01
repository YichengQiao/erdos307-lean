module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0172F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11633 : Nat.Prime 11633 := by norm_num

private theorem ecPrime101788751 : Nat.Prime 101788751 := by
  refine fastPratt 101788751 7 27 [2, 5, 5, 5, 5, 7, 11633] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11633

public theorem primeLeaf : Nat.Prime 101788751 := ecPrime101788751

end TailCertificate.DNew.P0172F0

public theorem TailCertificate.DNew.prime_101788751 : Nat.Prime 101788751 := TailCertificate.DNew.P0172F0.primeLeaf

#print axioms TailCertificate.DNew.prime_101788751


namespace TailCertificate.DNew.P0172F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime571 : Nat.Prime 571 := by norm_num

private theorem ecPrime8627 : Nat.Prime 8627 := by norm_num

private theorem ecPrime10253 : Nat.Prime 10253 := by norm_num

private theorem ecPrime47381 : Nat.Prime 47381 := by norm_num

private theorem ecPrime8381948218823 : Nat.Prime 8381948218823 := by
  refine fastPratt 8381948218823 5 43 [2, 8627, 10253, 47381] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime8627 | exact ecPrime10253 | exact ecPrime47381

private theorem ecPrime28716554597687599 : Nat.Prime 28716554597687599 := by
  refine fastPratt 28716554597687599 3 55 [2, 3, 571, 8381948218823] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime571 | exact ecPrime8381948218823

public theorem primeLeaf : Nat.Prime 28716554597687599 := ecPrime28716554597687599

end TailCertificate.DNew.P0172F1

public theorem TailCertificate.DNew.prime_28716554597687599 : Nat.Prime 28716554597687599 := TailCertificate.DNew.P0172F1.primeLeaf

#print axioms TailCertificate.DNew.prime_28716554597687599


namespace TailCertificate.DNew.P0172F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime763481 : Nat.Prime 763481 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime613 : Nat.Prime 613 := by norm_num

private theorem ecPrime1125469 : Nat.Prime 1125469 := by
  refine fastPratt 1125469 10 21 [2, 2, 3, 3, 3, 17, 613] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime613

private theorem ecPrime519966679 : Nat.Prime 519966679 := by
  refine fastPratt 519966679 3 29 [2, 3, 7, 11, 1125469] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime1125469

private theorem ecPrime9563874250179010743606148349443 : Nat.Prime 9563874250179010743606148349443 := by
  refine blsCheck 9563874250179010743606148349443 8393487528429126970010682182172 2381908080297594 1633307422470299 1 1633307422470298 52 [2, 3, 763481, 519966679] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime763481 | exact ecPrime519966679

public theorem primeLeaf : Nat.Prime 9563874250179010743606148349443 := ecPrime9563874250179010743606148349443

end TailCertificate.DNew.P0172F2

public theorem TailCertificate.DNew.prime_9563874250179010743606148349443 : Nat.Prime 9563874250179010743606148349443 := TailCertificate.DNew.P0172F2.primeLeaf

#print axioms TailCertificate.DNew.prime_9563874250179010743606148349443


namespace TailCertificate.DNew.P0172F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1877 : Nat.Prime 1877 := by norm_num

private theorem ecPrime3877 : Nat.Prime 3877 := by norm_num

private theorem ecPrime145542581 : Nat.Prime 145542581 := by
  refine fastPratt 145542581 2 28 [2, 2, 5, 1877, 3877] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1877 | exact ecPrime3877

private theorem ecPrime13972087777 : Nat.Prime 13972087777 := by
  refine fastPratt 13972087777 5 34 [2, 2, 2, 2, 2, 3, 145542581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime145542581

private theorem ecPrime419162633311 : Nat.Prime 419162633311 := by
  refine fastPratt 419162633311 3 39 [2, 3, 5, 13972087777] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13972087777

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime9011 : Nat.Prime 9011 := by norm_num

private theorem ecPrime9569683 : Nat.Prime 9569683 := by
  refine fastPratt 9569683 3 24 [2, 3, 3, 59, 9011] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime9011

private theorem ecPrime95696831 : Nat.Prime 95696831 := by
  refine fastPratt 95696831 17 27 [2, 5, 9569683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime9569683

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3671 : Nat.Prime 3671 := by norm_num

private theorem ecPrime20475266813 : Nat.Prime 20475266813 := by
  refine fastPratt 20475266813 2 35 [2, 2, 7, 7, 11, 13, 199, 3671] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime13 | exact ecPrime199 | exact ecPrime3671

private theorem ecPrime40950533627 : Nat.Prime 40950533627 := by
  refine fastPratt 40950533627 2 36 [2, 20475266813] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime20475266813

private theorem ecPrime7431754778078057980992295197926272968107 : Nat.Prime 7431754778078057980992295197926272968107 := by
  refine blsCheck 7431754778078057980992295197926272968107 1450690833633116859659929906970312843237 7837672591725672074 7688682930075318689 120 7688682930075318688 63 [2, 95696831, 40950533627] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime95696831 | exact ecPrime40950533627

private theorem ecPrime1239815333354520469131024835105925336449923363447286247 : Nat.Prime 1239815333354520469131024835105925336449923363447286247 := by
  refine fastPratt 1239815333354520469131024835105925336449923363447286247 5 180 [2, 199, 419162633311, 7431754778078057980992295197926272968107] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime199 | exact ecPrime419162633311 | exact ecPrime7431754778078057980992295197926272968107

public theorem primeLeaf : Nat.Prime 1239815333354520469131024835105925336449923363447286247 := ecPrime1239815333354520469131024835105925336449923363447286247

end TailCertificate.DNew.P0172F3

public theorem TailCertificate.DNew.prime_1239815333354520469131024835105925336449923363447286247 : Nat.Prime 1239815333354520469131024835105925336449923363447286247 := TailCertificate.DNew.P0172F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1239815333354520469131024835105925336449923363447286247

