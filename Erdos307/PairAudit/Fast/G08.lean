import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes8 : part 512 64 = [521, 523, 541, 547, 557, 563, 569, 571] := by decide +kernel
theorem tags8 : tagPart 512 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
