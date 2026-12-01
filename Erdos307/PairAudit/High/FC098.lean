import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b467_128 : segment (row 467) 128 4=true := by decide +kernel
theorem b468_0 : segment (row 468) 0 16=true := by decide +kernel
theorem b468_16 : segment (row 468) 16 16=true := by decide +kernel
theorem b468_32 : segment (row 468) 32 10=true := by decide +kernel
theorem b469_0 : segment (row 469) 0 1=true := by decide +kernel

end PairBits.High.Registry.Fast
