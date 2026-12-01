module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3445F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime3307 : Nat.Prime 3307 := by norm_num

private theorem ecPrime4457 : Nat.Prime 4457 := by norm_num

private theorem ecPrime52697 : Nat.Prime 52697 := by norm_num

private theorem ecPrime2845639 : Nat.Prime 2845639 := by
  refine fastPratt 2845639 3 22 [2, 3, 3, 3, 52697] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime52697

private theorem ecPrime34147669 : Nat.Prime 34147669 := by
  refine fastPratt 34147669 2 26 [2, 2, 3, 2845639] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2845639

private theorem ecPrime3871542816511249288588702749702198624493 : Nat.Prime 3871542816511249288588702749702198624493 := by
  refine blsCheck 3871542816511249288588702749702198624493 2551191310919426352348482349797851697526 561696977155138596 560699740617166507 12270 560699740617166506 59 [2, 2, 3, 3, 31, 3307, 4457, 34147669] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime3307 | exact ecPrime4457 | exact ecPrime34147669

public theorem primeLeaf : Nat.Prime 3871542816511249288588702749702198624493 := ecPrime3871542816511249288588702749702198624493

end TailCertificate.DNew.P3445F0

public theorem TailCertificate.DNew.prime_3871542816511249288588702749702198624493 : Nat.Prime 3871542816511249288588702749702198624493 := TailCertificate.DNew.P3445F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3871542816511249288588702749702198624493


namespace TailCertificate.DNew.P3445F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime26681 : Nat.Prime 26681 := by norm_num

private theorem ecPrime37847 : Nat.Prime 37847 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime107773 : Nat.Prime 107773 := by norm_num

private theorem ecPrime242489251 : Nat.Prime 242489251 := by
  refine fastPratt 242489251 10 28 [2, 3, 3, 5, 5, 5, 107773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime107773

private theorem ecPrime4951 : Nat.Prime 4951 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime433 : Nat.Prime 433 := by norm_num

private theorem ecPrime5471 : Nat.Prime 5471 := by norm_num

private theorem ecPrime7012071281 : Nat.Prime 7012071281 := by
  refine fastPratt 7012071281 3 33 [2, 2, 2, 2, 5, 37, 433, 5471] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37 | exact ecPrime433 | exact ecPrime5471

private theorem ecPrime4860347087712341 : Nat.Prime 4860347087712341 := by
  refine fastPratt 4860347087712341 2 53 [2, 2, 5, 7, 4951, 7012071281] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime4951 | exact ecPrime7012071281

private theorem ecPrime169021314239233957600920810656771273621831623170797165213128603936935688213 : Nat.Prime 169021314239233957600920810656771273621831623170797165213128603936935688213 := by
  refine blsCheck 169021314239233957600920810656771273621831623170797165213128603936935688213 70824405246439854758165687085614577170681229302710569509698431880952220019 99970675221429588133022724331290708 4879700167483004699914374199575793 16912 4879700167483004699914374199575792 117 [2, 2, 3, 7, 26681, 37847, 242489251, 4860347087712341] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime26681 | exact ecPrime37847 | exact ecPrime242489251 | exact ecPrime4860347087712341

public theorem primeLeaf : Nat.Prime 169021314239233957600920810656771273621831623170797165213128603936935688213 := ecPrime169021314239233957600920810656771273621831623170797165213128603936935688213

end TailCertificate.DNew.P3445F1

public theorem TailCertificate.DNew.prime_169021314239233957600920810656771273621831623170797165213128603936935688213 : Nat.Prime 169021314239233957600920810656771273621831623170797165213128603936935688213 := TailCertificate.DNew.P3445F1.primeLeaf

#print axioms TailCertificate.DNew.prime_169021314239233957600920810656771273621831623170797165213128603936935688213

