module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF827.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime827 : Nat.Prime 827 := by norm_num

public theorem primeLeaf : Nat.Prime 827 := ecPrime827

end TailCertificate.WF827.P0

public theorem TailCertificate.WF827.prime_827 : Nat.Prime 827 := TailCertificate.WF827.P0.primeLeaf

#print axioms TailCertificate.WF827.prime_827

