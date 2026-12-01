import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes14 : part 896 64 = [907, 911, 919, 929, 937, 941, 947, 953] := by decide +kernel
theorem tags14 : tagPart 896 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
