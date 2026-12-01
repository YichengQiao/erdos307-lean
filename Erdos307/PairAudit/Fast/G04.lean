import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes4 : part 256 64 = [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] := by decide +kernel
theorem tags4 : tagPart 256 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
