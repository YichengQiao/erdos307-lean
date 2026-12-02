module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF1747.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime1747 : Nat.Prime 1747 := by norm_num

public theorem primeLeaf : Nat.Prime 1747 := ecPrime1747

end TailCertificate.WF1747.P0

public theorem TailCertificate.WF1747.prime_1747 : Nat.Prime 1747 := TailCertificate.WF1747.P0.primeLeaf

#print axioms TailCertificate.WF1747.prime_1747

