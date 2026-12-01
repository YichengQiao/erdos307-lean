import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes24 : part 1536 52 = [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583] := by decide +kernel
theorem tags24 : tagPart 1536 52=true := by decide +kernel
end PairBits.CoreSearch.Numerical
