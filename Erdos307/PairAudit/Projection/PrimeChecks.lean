import Erdos307.PairAudit.Projection.Data
namespace PairBits.Projection
open PairBits.Low
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem all_primes : (List.range 2001).all (primeOK Fixed.heads table) = true := by decide +kernel
end PairBits.Projection
