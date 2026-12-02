module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF651101239.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime882251 : Nat.Prime 882251 := by norm_num

private theorem ecPrime651101239 : Nat.Prime 651101239 := by
  refine fastPratt 651101239 3 30 [2, 3, 3, 41, 882251] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime882251

public theorem primeLeaf : Nat.Prime 651101239 := ecPrime651101239

end TailCertificate.WF651101239.P0

public theorem TailCertificate.WF651101239.prime_651101239 : Nat.Prime 651101239 := TailCertificate.WF651101239.P0.primeLeaf

#print axioms TailCertificate.WF651101239.prime_651101239

