module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF15752568519517.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime491 : Nat.Prime 491 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime509 : Nat.Prime 509 := by norm_num

private theorem ecPrime154487 : Nat.Prime 154487 := by norm_num

private theorem ecPrime2673552023 : Nat.Prime 2673552023 := by
  refine fastPratt 2673552023 5 32 [2, 17, 509, 154487] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime509 | exact ecPrime154487

private theorem ecPrime15752568519517 : Nat.Prime 15752568519517 := by
  refine fastPratt 15752568519517 13 44 [2, 2, 3, 491, 2673552023] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime491 | exact ecPrime2673552023

public theorem primeLeaf : Nat.Prime 15752568519517 := ecPrime15752568519517

end TailCertificate.WF15752568519517.P0

public theorem TailCertificate.WF15752568519517.prime_15752568519517 : Nat.Prime 15752568519517 := TailCertificate.WF15752568519517.P0.primeLeaf

#print axioms TailCertificate.WF15752568519517.prime_15752568519517

