module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3379F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime919 : Nat.Prime 919 := by norm_num

private theorem ecPrime2153 : Nat.Prime 2153 := by norm_num

private theorem ecPrime3617 : Nat.Prime 3617 := by norm_num

private theorem ecPrime151104906752167 : Nat.Prime 151104906752167 := by
  refine fastPratt 151104906752167 6 48 [2, 3, 3, 3, 17, 23, 919, 2153, 3617] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime23 | exact ecPrime919 | exact ecPrime2153 | exact ecPrime3617

public theorem primeLeaf : Nat.Prime 151104906752167 := ecPrime151104906752167

end TailCertificate.DNew.P3379F0

public theorem TailCertificate.DNew.prime_151104906752167 : Nat.Prime 151104906752167 := TailCertificate.DNew.P3379F0.primeLeaf

#print axioms TailCertificate.DNew.prime_151104906752167


namespace TailCertificate.DNew.P3379F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime1597 : Nat.Prime 1597 := by norm_num

private theorem ecPrime4729 : Nat.Prime 4729 := by norm_num

private theorem ecPrime30208853 : Nat.Prime 30208853 := by
  refine fastPratt 30208853 2 25 [2, 2, 1597, 4729] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1597 | exact ecPrime4729

private theorem ecPrime19998260687 : Nat.Prime 19998260687 := by
  refine fastPratt 19998260687 5 35 [2, 331, 30208853] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime331 | exact ecPrime30208853

private theorem ecPrime1119902598473 : Nat.Prime 1119902598473 := by
  refine fastPratt 1119902598473 3 41 [2, 2, 2, 7, 19998260687] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19998260687

private theorem ecPrime15678636378623 : Nat.Prime 15678636378623 := by
  refine fastPratt 15678636378623 7 44 [2, 7, 1119902598473] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1119902598473

private theorem ecPrime376287273086953 : Nat.Prime 376287273086953 := by
  refine fastPratt 376287273086953 5 49 [2, 2, 2, 3, 15678636378623] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime15678636378623

private theorem ecPrime3419244547068410154361367487734622809 : Nat.Prime 3419244547068410154361367487734622809 := by
  refine blsCheck 3419244547068410154361367487734622809 2627460019054592491637279746223505683 743543651619819128 137317527573762293 6 137317527573762292 60 [2, 2, 2, 13, 19, 376287273086953] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime19 | exact ecPrime376287273086953

public theorem primeLeaf : Nat.Prime 3419244547068410154361367487734622809 := ecPrime3419244547068410154361367487734622809

end TailCertificate.DNew.P3379F1

public theorem TailCertificate.DNew.prime_3419244547068410154361367487734622809 : Nat.Prime 3419244547068410154361367487734622809 := TailCertificate.DNew.P3379F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3419244547068410154361367487734622809


namespace TailCertificate.DNew.P3379F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime337 : Nat.Prime 337 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime2423 : Nat.Prime 2423 := by norm_num

private theorem ecPrime23696941 : Nat.Prime 23696941 := by
  refine fastPratt 23696941 6 25 [2, 2, 3, 5, 163, 2423] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime163 | exact ecPrime2423

private theorem ecPrime142181647 : Nat.Prime 142181647 := by
  refine fastPratt 142181647 6 28 [2, 3, 23696941] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23696941

private theorem ecPrime51252411004434270677628538230355816273432793637563173 : Nat.Prime 51252411004434270677628538230355816273432793637563173 := by
  refine blsCheck 51252411004434270677628538230355816273432793637563173 10256589935678839312311764666599314341022416783528136 3301045717324185564 2404324783904382011 4703392497304583 2404324783904382010 62 [2, 2, 3, 89, 251, 257, 337, 142181647] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime89 | exact ecPrime251 | exact ecPrime257 | exact ecPrime337 | exact ecPrime142181647

public theorem primeLeaf : Nat.Prime 51252411004434270677628538230355816273432793637563173 := ecPrime51252411004434270677628538230355816273432793637563173

end TailCertificate.DNew.P3379F2

public theorem TailCertificate.DNew.prime_51252411004434270677628538230355816273432793637563173 : Nat.Prime 51252411004434270677628538230355816273432793637563173 := TailCertificate.DNew.P3379F2.primeLeaf

#print axioms TailCertificate.DNew.prime_51252411004434270677628538230355816273432793637563173

