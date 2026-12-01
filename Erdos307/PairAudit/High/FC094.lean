import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b466_240 : segment (row 466) 240 16=true := by decide +kernel
theorem b466_256 : segment (row 466) 256 16=true := by decide +kernel
theorem b466_272 : segment (row 466) 272 16=true := by decide +kernel

end PairBits.High.Registry.Fast
