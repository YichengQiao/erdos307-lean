module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF90709.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime90709 : Nat.Prime 90709 := by norm_num

public theorem primeLeaf : Nat.Prime 90709 := ecPrime90709

end TailCertificate.WF90709.P0

public theorem TailCertificate.WF90709.prime_90709 : Nat.Prime 90709 := TailCertificate.WF90709.P0.primeLeaf

#print axioms TailCertificate.WF90709.prime_90709

