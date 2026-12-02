module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF3355161821256644592331627667.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime19843 : Nat.Prime 19843 := by norm_num

private theorem ecPrime24691 : Nat.Prime 24691 := by norm_num

private theorem ecPrime3355161821256644592331627667 : Nat.Prime 3355161821256644592331627667 := by
  refine blsCheck 3355161821256644592331627667 3280977551173893842867412567 59773108586 15492304073 939078 15492304072 36 [2, 61, 19843, 24691] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime19843 | exact ecPrime24691

public theorem primeLeaf : Nat.Prime 3355161821256644592331627667 := ecPrime3355161821256644592331627667

end TailCertificate.WF3355161821256644592331627667.P0

public theorem TailCertificate.WF3355161821256644592331627667.prime_3355161821256644592331627667 : Nat.Prime 3355161821256644592331627667 := TailCertificate.WF3355161821256644592331627667.P0.primeLeaf

#print axioms TailCertificate.WF3355161821256644592331627667.prime_3355161821256644592331627667

