import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes10 : part 640 64 = [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701] := by decide +kernel
theorem tags10 : tagPart 640 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
