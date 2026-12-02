module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF1433.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime1433 : Nat.Prime 1433 := by norm_num

public theorem primeLeaf : Nat.Prime 1433 := ecPrime1433

end TailCertificate.WF1433.P0

public theorem TailCertificate.WF1433.prime_1433 : Nat.Prime 1433 := TailCertificate.WF1433.P0.primeLeaf

#print axioms TailCertificate.WF1433.prime_1433

