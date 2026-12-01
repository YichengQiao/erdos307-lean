import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes2 : part 128 64 = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] := by decide +kernel
theorem tags2 : tagPart 128 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
