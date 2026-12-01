import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes11 : part 704 64 = [709, 719, 727, 733, 739, 743, 751, 757, 761] := by decide +kernel
theorem tags11 : tagPart 704 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
