import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b015_0 : segment (row 15) 0 10=true := by decide +kernel
theorem b016_0 : segment (row 16) 0 1=true := by decide +kernel
theorem b017_0 : segment (row 17) 0 16=true := by decide +kernel
theorem b017_16 : segment (row 17) 16 6=true := by decide +kernel
theorem b018_0 : segment (row 18) 0 5=true := by decide +kernel
theorem b019_0 : segment (row 19) 0 5=true := by decide +kernel
theorem b020_0 : segment (row 20) 0 1=true := by decide +kernel
theorem b021_0 : segment (row 21) 0 2=true := by decide +kernel
theorem b022_0 : segment (row 22) 0 1=true := by decide +kernel
theorem b023_0 : segment (row 23) 0 1=true := by decide +kernel

end PairBits.High.Registry.Fast
