module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2576F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime47041 : Nat.Prime 47041 := by norm_num

public theorem primeLeaf : Nat.Prime 47041 := ecPrime47041

end TailCertificate.DNew.P2576F0

public theorem TailCertificate.DNew.prime_47041 : Nat.Prime 47041 := TailCertificate.DNew.P2576F0.primeLeaf

#print axioms TailCertificate.DNew.prime_47041


namespace TailCertificate.DNew.P2576F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime379 : Nat.Prime 379 := by norm_num

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime9283873 : Nat.Prime 9283873 := by
  refine fastPratt 9283873 10 24 [2, 2, 2, 2, 2, 3, 13, 43, 173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime43 | exact ecPrime173

private theorem ecPrime37135493 : Nat.Prime 37135493 := by
  refine fastPratt 37135493 2 26 [2, 2, 9283873] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime9283873

private theorem ecPrime1636086063304325323 : Nat.Prime 1636086063304325323 := by
  refine fastPratt 1636086063304325323 11 61 [2, 3, 3, 89, 149, 379, 487, 37135493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime89 | exact ecPrime149 | exact ecPrime379 | exact ecPrime487 | exact ecPrime37135493

public theorem primeLeaf : Nat.Prime 1636086063304325323 := ecPrime1636086063304325323

end TailCertificate.DNew.P2576F1

public theorem TailCertificate.DNew.prime_1636086063304325323 : Nat.Prime 1636086063304325323 := TailCertificate.DNew.P2576F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1636086063304325323


namespace TailCertificate.DNew.P2576F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime565769 : Nat.Prime 565769 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime1433 : Nat.Prime 1433 := by norm_num

private theorem ecPrime71957556193 : Nat.Prime 71957556193 := by
  refine fastPratt 71957556193 5 37 [2, 2, 2, 2, 2, 3, 37, 67, 211, 1433] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime67 | exact ecPrime211 | exact ecPrime1433

private theorem ecPrime40813 : Nat.Prime 40813 := by norm_num

private theorem ecPrime308927 : Nat.Prime 308927 := by norm_num

private theorem ecPrime412127 : Nat.Prime 412127 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime50131 : Nat.Prime 50131 := by norm_num

private theorem ecPrime5013101 : Nat.Prime 5013101 := by
  refine fastPratt 5013101 2 23 [2, 2, 5, 5, 50131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime50131

private theorem ecPrime74377233929773 : Nat.Prime 74377233929773 := by
  refine fastPratt 74377233929773 2 47 [2, 2, 3, 3, 412127, 5013101] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime412127 | exact ecPrime5013101

private theorem ecPrime106178694100166626299926084162158889964294562410064561729587420294527329477 : Nat.Prime 106178694100166626299926084162158889964294562410064561729587420294527329477 := by
  refine blsCheck 106178694100166626299926084162158889964294562410064561729587420294527329477 104322730341732078854161646885310740934149916659687176894900019661633232912 11253190094527183541798676 6459301952922374832128273 838467182633069739241503 6459301952922374832128272 84 [2, 2, 3, 40813, 308927, 74377233929773] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime40813 | exact ecPrime308927 | exact ecPrime74377233929773

private theorem ecPrime8645356935025682474465484616813280686452114357533412275468695410055128494994291031606961819 : Nat.Prime 8645356935025682474465484616813280686452114357533412275468695410055128494994291031606961819 := by
  refine fastPratt 8645356935025682474465484616813280686452114357533412275468695410055128494994291031606961819 2 303 [2, 565769, 71957556193, 106178694100166626299926084162158889964294562410064561729587420294527329477] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime565769 | exact ecPrime71957556193 | exact ecPrime106178694100166626299926084162158889964294562410064561729587420294527329477

public theorem primeLeaf : Nat.Prime 8645356935025682474465484616813280686452114357533412275468695410055128494994291031606961819 := ecPrime8645356935025682474465484616813280686452114357533412275468695410055128494994291031606961819

end TailCertificate.DNew.P2576F2

public theorem TailCertificate.DNew.prime_8645356935025682474465484616813280686452114357533412275468695410055128494994291031606961819 : Nat.Prime 8645356935025682474465484616813280686452114357533412275468695410055128494994291031606961819 := TailCertificate.DNew.P2576F2.primeLeaf

#print axioms TailCertificate.DNew.prime_8645356935025682474465484616813280686452114357533412275468695410055128494994291031606961819

