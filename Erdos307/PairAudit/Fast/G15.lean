import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes15 : part 960 64 = [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021] := by decide +kernel
theorem tags15 : tagPart 960 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
