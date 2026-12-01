import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes7 : part 448 64 = [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] := by decide +kernel
theorem tags7 : tagPart 448 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
