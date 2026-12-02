module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF4396813.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime3079 : Nat.Prime 3079 := by norm_num

private theorem ecPrime4396813 : Nat.Prime 4396813 := by
  refine fastPratt 4396813 2 23 [2, 2, 3, 7, 17, 3079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime3079

public theorem primeLeaf : Nat.Prime 4396813 := ecPrime4396813

end TailCertificate.WF4396813.P0

public theorem TailCertificate.WF4396813.prime_4396813 : Nat.Prime 4396813 := TailCertificate.WF4396813.P0.primeLeaf

#print axioms TailCertificate.WF4396813.prime_4396813

