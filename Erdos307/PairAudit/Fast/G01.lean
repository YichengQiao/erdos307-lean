import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes1 : part 64 64 = [107, 109, 113, 127] := by decide +kernel
theorem tags1 : tagPart 64 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
