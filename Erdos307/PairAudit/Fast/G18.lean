import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes18 : part 1152 64 = [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213] := by decide +kernel
theorem tags18 : tagPart 1152 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
