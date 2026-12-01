import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b742_0 : segment (row 742) 0 4=true := by decide +kernel
theorem b743_0 : segment (row 743) 0 5=true := by decide +kernel
theorem b744_0 : segment (row 744) 0 5=true := by decide +kernel
theorem b745_0 : segment (row 745) 0 16=true := by decide +kernel
theorem b745_16 : segment (row 745) 16 15=true := by decide +kernel

end PairBits.High.Registry.Fast
