import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes3 : part 192 64 = [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by decide +kernel
theorem tags3 : tagPart 192 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
