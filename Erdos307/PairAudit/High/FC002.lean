import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b009_64 : segment (row 9) 64 16=true := by decide +kernel
theorem b009_80 : segment (row 9) 80 16=true := by decide +kernel
theorem b009_96 : segment (row 9) 96 2=true := by decide +kernel
theorem b010_0 : segment (row 10) 0 1=true := by decide +kernel
theorem b011_0 : segment (row 11) 0 1=true := by decide +kernel
theorem b012_0 : segment (row 12) 0 1=true := by decide +kernel
theorem b013_0 : segment (row 13) 0 2=true := by decide +kernel
theorem b014_0 : segment (row 14) 0 5=true := by decide +kernel

end PairBits.High.Registry.Fast
