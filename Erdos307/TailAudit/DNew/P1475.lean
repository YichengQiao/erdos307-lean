module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1475F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime15467 : Nat.Prime 15467 := by norm_num

private theorem ecPrime1061 : Nat.Prime 1061 := by norm_num

private theorem ecPrime2143 : Nat.Prime 2143 := by norm_num

private theorem ecPrime4547447 : Nat.Prime 4547447 := by
  refine fastPratt 4547447 5 23 [2, 1061, 2143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1061 | exact ecPrime2143

private theorem ecPrime27284683 : Nat.Prime 27284683 := by
  refine fastPratt 27284683 2 25 [2, 3, 4547447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4547447

private theorem ecPrime5064146303533 : Nat.Prime 5064146303533 := by
  refine fastPratt 5064146303533 6 43 [2, 2, 3, 15467, 27284683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime15467 | exact ecPrime27284683

private theorem ecPrime3775908316297086980906089706807 : Nat.Prime 3775908316297086980906089706807 := by
  refine blsCheck 3775908316297086980906089706807 2729354526126349069427380580280 496286337746234 164031073600049 15 164031073600048 49 [2, 7, 7, 5064146303533] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime5064146303533

public theorem primeLeaf : Nat.Prime 3775908316297086980906089706807 := ecPrime3775908316297086980906089706807

end TailCertificate.DNew.P1475F0

public theorem TailCertificate.DNew.prime_3775908316297086980906089706807 : Nat.Prime 3775908316297086980906089706807 := TailCertificate.DNew.P1475F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3775908316297086980906089706807


namespace TailCertificate.DNew.P1475F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime739 : Nat.Prime 739 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime22013 : Nat.Prime 22013 := by norm_num

private theorem ecPrime20075857 : Nat.Prime 20075857 := by
  refine fastPratt 20075857 10 25 [2, 2, 2, 2, 3, 19, 22013] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime22013

private theorem ecPrime59344233293 : Nat.Prime 59344233293 := by
  refine fastPratt 59344233293 2 36 [2, 2, 739, 20075857] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime739 | exact ecPrime20075857

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1949 : Nat.Prime 1949 := by norm_num

private theorem ecPrime4877 : Nat.Prime 4877 := by norm_num

private theorem ecPrime12041 : Nat.Prime 12041 := by norm_num

private theorem ecPrime1602341890703 : Nat.Prime 1602341890703 := by
  refine fastPratt 1602341890703 5 41 [2, 7, 1949, 4877, 12041] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1949 | exact ecPrime4877 | exact ecPrime12041

private theorem ecPrime41660889158279 : Nat.Prime 41660889158279 := by
  refine fastPratt 41660889158279 17 46 [2, 13, 1602341890703] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime1602341890703

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime941 : Nat.Prime 941 := by norm_num

private theorem ecPrime1289 : Nat.Prime 1289 := by norm_num

private theorem ecPrime4957 : Nat.Prime 4957 := by norm_num

private theorem ecPrime15053 : Nat.Prime 15053 := by norm_num

private theorem ecPrime1810149801384581 : Nat.Prime 1810149801384581 := by
  refine fastPratt 1810149801384581 2 51 [2, 2, 5, 941, 1289, 4957, 15053] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime941 | exact ecPrime1289 | exact ecPrime4957 | exact ecPrime15053

private theorem ecPrime22815860357809319922270303224181434359087610287105333767050766366200436509932507 : Nat.Prime 22815860357809319922270303224181434359087610287105333767050766366200436509932507 := by
  refine partialOrder 22815860357809319922270303224181434359087610287105333767050766366200436509932507 10005812562542325468458873682443014059218166500274859436669879261033498434276547 187962349678495588046360241625536813408294 138 [2, 3, 7, 59344233293, 41660889158279, 1810149801384581] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime59344233293 | exact ecPrime41660889158279 | exact ecPrime1810149801384581

public theorem primeLeaf : Nat.Prime 22815860357809319922270303224181434359087610287105333767050766366200436509932507 := ecPrime22815860357809319922270303224181434359087610287105333767050766366200436509932507

end TailCertificate.DNew.P1475F1

public theorem TailCertificate.DNew.prime_22815860357809319922270303224181434359087610287105333767050766366200436509932507 : Nat.Prime 22815860357809319922270303224181434359087610287105333767050766366200436509932507 := TailCertificate.DNew.P1475F1.primeLeaf

#print axioms TailCertificate.DNew.prime_22815860357809319922270303224181434359087610287105333767050766366200436509932507

