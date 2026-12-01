module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1375F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime647 : Nat.Prime 647 := by norm_num

private theorem ecPrime668617 : Nat.Prime 668617 := by norm_num

private theorem ecPrime1331528022523 : Nat.Prime 1331528022523 := by
  refine fastPratt 1331528022523 2 41 [2, 3, 3, 3, 3, 19, 647, 668617] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime647 | exact ecPrime668617

private theorem ecPrime39945840675691 : Nat.Prime 39945840675691 := by
  refine fastPratt 39945840675691 2 46 [2, 3, 5, 1331528022523] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1331528022523

public theorem primeLeaf : Nat.Prime 39945840675691 := ecPrime39945840675691

end TailCertificate.DNew.P1375F0

public theorem TailCertificate.DNew.prime_39945840675691 : Nat.Prime 39945840675691 := TailCertificate.DNew.P1375F0.primeLeaf

#print axioms TailCertificate.DNew.prime_39945840675691


namespace TailCertificate.DNew.P1375F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime789709 : Nat.Prime 789709 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime929897 : Nat.Prime 929897 := by norm_num

private theorem ecPrime451929943 : Nat.Prime 451929943 := by
  refine fastPratt 451929943 6 29 [2, 3, 3, 3, 3, 3, 929897] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime929897

private theorem ecPrime46096854187 : Nat.Prime 46096854187 := by
  refine fastPratt 46096854187 2 36 [2, 3, 17, 451929943] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime451929943

private theorem ecPrime276581125123 : Nat.Prime 276581125123 := by
  refine fastPratt 276581125123 2 39 [2, 3, 46096854187] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime46096854187

private theorem ecPrime357193188246413387918570837801305423807 : Nat.Prime 357193188246413387918570837801305423807 := by
  refine partialOrder 357193188246413387918570837801305423807 228547665565259077301735878347348419145 27520744071209660082 65 [2, 3, 3, 7, 789709, 276581125123] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime789709 | exact ecPrime276581125123

public theorem primeLeaf : Nat.Prime 357193188246413387918570837801305423807 := ecPrime357193188246413387918570837801305423807

end TailCertificate.DNew.P1375F1

public theorem TailCertificate.DNew.prime_357193188246413387918570837801305423807 : Nat.Prime 357193188246413387918570837801305423807 := TailCertificate.DNew.P1375F1.primeLeaf

#print axioms TailCertificate.DNew.prime_357193188246413387918570837801305423807


namespace TailCertificate.DNew.P1375F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime4459333 : Nat.Prime 4459333 := by
  refine fastPratt 4459333 2 23 [2, 2, 3, 23, 107, 151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime107 | exact ecPrime151

private theorem ecPrime44593331 : Nat.Prime 44593331 := by
  refine fastPratt 44593331 2 26 [2, 5, 4459333] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime4459333

private theorem ecPrime1699 : Nat.Prime 1699 := by norm_num

private theorem ecPrime60761 : Nat.Prime 60761 := by norm_num

private theorem ecPrime475807 : Nat.Prime 475807 := by norm_num

private theorem ecPrime1473568650203191 : Nat.Prime 1473568650203191 := by
  refine fastPratt 1473568650203191 3 51 [2, 3, 5, 1699, 60761, 475807] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1699 | exact ecPrime60761 | exact ecPrime475807

private theorem ecPrime6797684307683868012827737847913345092569511269036646894299 : Nat.Prime 6797684307683868012827737847913345092569511269036646894299 := by
  refine blsCheck 6797684307683868012827737847913345092569511269036646894299 367096745872143698850757484867023385258357998894020757334 330002322209204718093527862 153449920809151700531452639 62420 153449920809151700531452638 89 [2, 3, 3, 3, 3, 31, 44593331, 1473568650203191] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime44593331 | exact ecPrime1473568650203191

public theorem primeLeaf : Nat.Prime 6797684307683868012827737847913345092569511269036646894299 := ecPrime6797684307683868012827737847913345092569511269036646894299

end TailCertificate.DNew.P1375F2

public theorem TailCertificate.DNew.prime_6797684307683868012827737847913345092569511269036646894299 : Nat.Prime 6797684307683868012827737847913345092569511269036646894299 := TailCertificate.DNew.P1375F2.primeLeaf

#print axioms TailCertificate.DNew.prime_6797684307683868012827737847913345092569511269036646894299

