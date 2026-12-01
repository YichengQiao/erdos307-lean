import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes12 : part 768 64 = [769, 773, 787, 797, 809, 811, 821, 823, 827, 829] := by decide +kernel
theorem tags12 : tagPart 768 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
