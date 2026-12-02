module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF4973.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime4973 : Nat.Prime 4973 := by norm_num

public theorem primeLeaf : Nat.Prime 4973 := ecPrime4973

end TailCertificate.WF4973.P0

public theorem TailCertificate.WF4973.prime_4973 : Nat.Prime 4973 := TailCertificate.WF4973.P0.primeLeaf

#print axioms TailCertificate.WF4973.prime_4973

