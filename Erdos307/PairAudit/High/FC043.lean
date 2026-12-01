import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b218_0 : segment (row 218) 0 16=true := by decide +kernel
theorem b218_16 : segment (row 218) 16 15=true := by decide +kernel
theorem b219_0 : segment (row 219) 0 4=true := by decide +kernel
theorem b220_0 : segment (row 220) 0 4=true := by decide +kernel
theorem b221_0 : segment (row 221) 0 2=true := by decide +kernel

end PairBits.High.Registry.Fast
