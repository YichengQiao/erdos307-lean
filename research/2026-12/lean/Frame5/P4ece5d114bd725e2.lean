module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF487933595522731419612554284932916736678203630317041.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime2957 : Nat.Prime 2957 := by norm_num

private theorem ecPrime194027 : Nat.Prime 194027 := by norm_num

private theorem ecPrime68848540681 : Nat.Prime 68848540681 := by
  refine fastPratt 68848540681 11 37 [2, 2, 2, 3, 5, 2957, 194027] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime2957 | exact ecPrime194027

private theorem ecPrime50821 : Nat.Prime 50821 := by norm_num

private theorem ecPrime420613 : Nat.Prime 420613 := by norm_num

private theorem ecPrime612841 : Nat.Prime 612841 := by norm_num

private theorem ecPrime131000728365985931 : Nat.Prime 131000728365985931 := by
  refine fastPratt 131000728365985931 2 57 [2, 5, 50821, 420613, 612841] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime50821 | exact ecPrime420613 | exact ecPrime612841

private theorem ecPrime487933595522731419612554284932916736678203630317041 : Nat.Prime 487933595522731419612554284932916736678203630317041 := by
  refine partialOrder 487933595522731419612554284932916736678203630317041 128923087679561852064036276764101202569319838482209 2782967121679675491650356184434160 112 [2, 2, 2, 2, 5, 7, 19, 29, 68848540681, 131000728365985931] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime19 | exact ecPrime29 | exact ecPrime68848540681 | exact ecPrime131000728365985931

public theorem primeLeaf : Nat.Prime 487933595522731419612554284932916736678203630317041 := ecPrime487933595522731419612554284932916736678203630317041

end TailCertificate.WF487933595522731419612554284932916736678203630317041.P0

public theorem TailCertificate.WF487933595522731419612554284932916736678203630317041.prime_487933595522731419612554284932916736678203630317041 : Nat.Prime 487933595522731419612554284932916736678203630317041 := TailCertificate.WF487933595522731419612554284932916736678203630317041.P0.primeLeaf

#print axioms TailCertificate.WF487933595522731419612554284932916736678203630317041.prime_487933595522731419612554284932916736678203630317041

