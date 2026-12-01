import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b297_32 : segment (row 297) 32 12=true := by decide +kernel
theorem b298_0 : segment (row 298) 0 2=true := by decide +kernel
theorem b299_0 : segment (row 299) 0 8=true := by decide +kernel
theorem b300_0 : segment (row 300) 0 3=true := by decide +kernel
theorem b301_0 : segment (row 301) 0 1=true := by decide +kernel
theorem b302_0 : segment (row 302) 0 9=true := by decide +kernel

end PairBits.High.Registry.Fast
