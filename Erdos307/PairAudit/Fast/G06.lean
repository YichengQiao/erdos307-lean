import Erdos307.PairAudit.Fast.Data
namespace PairBits.CoreSearch.Numerical
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem primes6 : part 384 64 = [389, 397, 401, 409, 419, 421, 431, 433, 439, 443] := by decide +kernel
theorem tags6 : tagPart 384 64=true := by decide +kernel
end PairBits.CoreSearch.Numerical
