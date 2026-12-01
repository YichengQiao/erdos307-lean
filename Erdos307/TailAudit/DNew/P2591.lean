module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2591F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19753 : Nat.Prime 19753 := by norm_num

private theorem ecPrime916061 : Nat.Prime 916061 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime1741 : Nat.Prime 1741 := by norm_num

private theorem ecPrime28697 : Nat.Prime 28697 := by norm_num

private theorem ecPrime299768863 : Nat.Prime 299768863 := by
  refine fastPratt 299768863 3 29 [2, 3, 1741, 28697] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1741 | exact ecPrime28697

private theorem ecPrime24581046767 : Nat.Prime 24581046767 := by
  refine fastPratt 24581046767 5 35 [2, 41, 299768863] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime299768863

private theorem ecPrime8646811500451118209 : Nat.Prime 8646811500451118209 := by
  refine fastPratt 8646811500451118209 7 63 [2, 2, 2, 2, 2, 2, 2, 3, 916061, 24581046767] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime916061 | exact ecPrime24581046767

private theorem ecPrime6148816832462793767365573 : Nat.Prime 6148816832462793767365573 := by
  refine fastPratt 6148816832462793767365573 2 83 [2, 2, 3, 3, 19753, 8646811500451118209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19753 | exact ecPrime8646811500451118209

public theorem primeLeaf : Nat.Prime 6148816832462793767365573 := ecPrime6148816832462793767365573

end TailCertificate.DNew.P2591F0

public theorem TailCertificate.DNew.prime_6148816832462793767365573 : Nat.Prime 6148816832462793767365573 := TailCertificate.DNew.P2591F0.primeLeaf

#print axioms TailCertificate.DNew.prime_6148816832462793767365573


namespace TailCertificate.DNew.P2591F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5387 : Nat.Prime 5387 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime9311 : Nat.Prime 9311 := by norm_num

private theorem ecPrime7430179 : Nat.Prime 7430179 := by
  refine fastPratt 7430179 3 23 [2, 3, 7, 19, 9311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime9311

private theorem ecPrime386369309 : Nat.Prime 386369309 := by
  refine fastPratt 386369309 2 29 [2, 2, 13, 7430179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime7430179

private theorem ecPrime280386926752550358376093430545809270473 : Nat.Prime 280386926752550358376093430545809270473 := by
  refine blsCheck 280386926752550358376093430545809270473 22864458668283790899859451247958862001 16650971740664 5337364092791 1011296706738 5337364092790 44 [2, 2, 2, 5387, 386369309] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5387 | exact ecPrime386369309

public theorem primeLeaf : Nat.Prime 280386926752550358376093430545809270473 := ecPrime280386926752550358376093430545809270473

end TailCertificate.DNew.P2591F1

public theorem TailCertificate.DNew.prime_280386926752550358376093430545809270473 : Nat.Prime 280386926752550358376093430545809270473 := TailCertificate.DNew.P2591F1.primeLeaf

#print axioms TailCertificate.DNew.prime_280386926752550358376093430545809270473


namespace TailCertificate.DNew.P2591F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime3593 : Nat.Prime 3593 := by norm_num

private theorem ecPrime5527 : Nat.Prime 5527 := by norm_num

private theorem ecPrime45959 : Nat.Prime 45959 := by norm_num

private theorem ecPrime8372901614867527 : Nat.Prime 8372901614867527 := by
  refine fastPratt 8372901614867527 3 53 [2, 3, 11, 139, 3593, 5527, 45959] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime139 | exact ecPrime3593 | exact ecPrime5527 | exact ecPrime45959

private theorem ecPrime21227258184821276943027341761765196276252735639 : Nat.Prime 21227258184821276943027341761765196276252735639 := by
  refine blsCheck 21227258184821276943027341761765196276252735639 844632745096343249094163764467182966874671185 217695441986555702 138836214106533729 447914611720 138836214106533728 58 [2, 13, 8372901614867527] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime8372901614867527

public theorem primeLeaf : Nat.Prime 21227258184821276943027341761765196276252735639 := ecPrime21227258184821276943027341761765196276252735639

end TailCertificate.DNew.P2591F2

public theorem TailCertificate.DNew.prime_21227258184821276943027341761765196276252735639 : Nat.Prime 21227258184821276943027341761765196276252735639 := TailCertificate.DNew.P2591F2.primeLeaf

#print axioms TailCertificate.DNew.prime_21227258184821276943027341761765196276252735639

