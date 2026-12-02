module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF13163.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime13163 : Nat.Prime 13163 := by norm_num

public theorem primeLeaf : Nat.Prime 13163 := ecPrime13163

end TailCertificate.WF13163.P0

public theorem TailCertificate.WF13163.prime_13163 : Nat.Prime 13163 := TailCertificate.WF13163.P0.primeLeaf

#print axioms TailCertificate.WF13163.prime_13163

