import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes16 : part 1024 64 = [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087] := by decide +kernel
theorem tags16 : tagPart 1024 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
