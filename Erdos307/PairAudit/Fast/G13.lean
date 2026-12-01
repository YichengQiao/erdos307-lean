import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes13 : part 832 64 = [839, 853, 857, 859, 863, 877, 881, 883, 887] := by decide +kernel
theorem tags13 : tagPart 832 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
