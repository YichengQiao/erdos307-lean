import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b190_160 : segment (row 190) 160 16=true := by decide +kernel
theorem b190_176 : segment (row 190) 176 16=true := by decide +kernel
theorem b190_192 : segment (row 190) 192 9=true := by decide +kernel
theorem b191_0 : segment (row 191) 0 1=true := by decide +kernel
theorem b192_0 : segment (row 192) 0 2=true := by decide +kernel
theorem b193_0 : segment (row 193) 0 1=true := by decide +kernel

end PairBits.High.Registry.Fast
