import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes20 : part 1280 64 = [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327] := by decide +kernel
theorem tags20 : tagPart 1280 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
