module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF4733.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime4733 : Nat.Prime 4733 := by norm_num

public theorem primeLeaf : Nat.Prime 4733 := ecPrime4733

end TailCertificate.WF4733.P0

public theorem TailCertificate.WF4733.prime_4733 : Nat.Prime 4733 := TailCertificate.WF4733.P0.primeLeaf

#print axioms TailCertificate.WF4733.prime_4733

