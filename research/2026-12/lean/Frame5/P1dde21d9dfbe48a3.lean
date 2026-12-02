module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF5683.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime5683 : Nat.Prime 5683 := by norm_num

public theorem primeLeaf : Nat.Prime 5683 := ecPrime5683

end TailCertificate.WF5683.P0

public theorem TailCertificate.WF5683.prime_5683 : Nat.Prime 5683 := TailCertificate.WF5683.P0.primeLeaf

#print axioms TailCertificate.WF5683.prime_5683

