import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes23 : part 1472 64 = [1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531] := by decide +kernel
theorem tags23 : tagPart 1472 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
