module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF373561.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime373561 : Nat.Prime 373561 := by norm_num

public theorem primeLeaf : Nat.Prime 373561 := ecPrime373561

end TailCertificate.WF373561.P0

public theorem TailCertificate.WF373561.prime_373561 : Nat.Prime 373561 := TailCertificate.WF373561.P0.primeLeaf

#print axioms TailCertificate.WF373561.prime_373561

