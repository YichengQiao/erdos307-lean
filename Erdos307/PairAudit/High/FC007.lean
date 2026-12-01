import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b033_16 : segment (row 33) 16 16=true := by decide +kernel
theorem b034_0 : segment (row 34) 0 2=true := by decide +kernel
theorem b035_0 : segment (row 35) 0 1=true := by decide +kernel
theorem b036_0 : segment (row 36) 0 1=true := by decide +kernel
theorem b037_0 : segment (row 37) 0 3=true := by decide +kernel
theorem b038_0 : segment (row 38) 0 1=true := by decide +kernel
theorem b039_0 : segment (row 39) 0 1=true := by decide +kernel
theorem b040_0 : segment (row 40) 0 5=true := by decide +kernel
theorem b041_0 : segment (row 41) 0 1=true := by decide +kernel
theorem b042_0 : segment (row 42) 0 3=true := by decide +kernel

end PairBits.High.Registry.Fast
