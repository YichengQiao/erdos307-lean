import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes0 : part 0 64 = [] := by decide +kernel
theorem tags0 : tagPart 0 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
