module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF12676694772767.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime2089 : Nat.Prime 2089 := by norm_num

private theorem ecPrime440179 : Nat.Prime 440179 := by norm_num

private theorem ecPrime12676694772767 : Nat.Prime 12676694772767 := by
  refine fastPratt 12676694772767 5 44 [2, 61, 113, 2089, 440179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime113 | exact ecPrime2089 | exact ecPrime440179

public theorem primeLeaf : Nat.Prime 12676694772767 := ecPrime12676694772767

end TailCertificate.WF12676694772767.P0

public theorem TailCertificate.WF12676694772767.prime_12676694772767 : Nat.Prime 12676694772767 := TailCertificate.WF12676694772767.P0.primeLeaf

#print axioms TailCertificate.WF12676694772767.prime_12676694772767

