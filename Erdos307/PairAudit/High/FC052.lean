import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b274_0 : segment (row 274) 0 1=true := by decide +kernel
theorem b275_0 : segment (row 275) 0 3=true := by decide +kernel
theorem b276_0 : segment (row 276) 0 3=true := by decide +kernel
theorem b277_0 : segment (row 277) 0 1=true := by decide +kernel
theorem b278_0 : segment (row 278) 0 16=true := by decide +kernel
theorem b278_16 : segment (row 278) 16 16=true := by decide +kernel
theorem b278_32 : segment (row 278) 32 4=true := by decide +kernel

end PairBits.High.Registry.Fast
