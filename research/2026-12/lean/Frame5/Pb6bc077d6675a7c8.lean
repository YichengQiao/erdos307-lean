module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF757.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime757 : Nat.Prime 757 := by norm_num

public theorem primeLeaf : Nat.Prime 757 := ecPrime757

end TailCertificate.WF757.P0

public theorem TailCertificate.WF757.prime_757 : Nat.Prime 757 := TailCertificate.WF757.P0.primeLeaf

#print axioms TailCertificate.WF757.prime_757

