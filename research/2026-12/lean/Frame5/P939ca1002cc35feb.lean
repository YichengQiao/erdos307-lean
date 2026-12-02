module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF20493019.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime12511 : Nat.Prime 12511 := by norm_num

private theorem ecPrime20493019 : Nat.Prime 20493019 := by
  refine fastPratt 20493019 3 25 [2, 3, 3, 7, 13, 12511] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime12511

public theorem primeLeaf : Nat.Prime 20493019 := ecPrime20493019

end TailCertificate.WF20493019.P0

public theorem TailCertificate.WF20493019.prime_20493019 : Nat.Prime 20493019 := TailCertificate.WF20493019.P0.primeLeaf

#print axioms TailCertificate.WF20493019.prime_20493019

