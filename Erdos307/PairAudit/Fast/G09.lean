import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes9 : part 576 64 = [577, 587, 593, 599, 601, 607, 613, 617, 619, 631] := by decide +kernel
theorem tags9 : tagPart 576 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
