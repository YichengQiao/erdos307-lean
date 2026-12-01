import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes5 : part 320 64 = [331, 337, 347, 349, 353, 359, 367, 373, 379, 383] := by decide +kernel
theorem tags5 : tagPart 320 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
