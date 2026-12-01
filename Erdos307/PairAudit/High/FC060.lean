import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b314_0 : segment (row 314) 0 16=true := by decide +kernel
theorem b314_16 : segment (row 314) 16 1=true := by decide +kernel
theorem b315_0 : segment (row 315) 0 2=true := by decide +kernel
theorem b316_0 : segment (row 316) 0 3=true := by decide +kernel
theorem b317_0 : segment (row 317) 0 5=true := by decide +kernel
theorem b318_0 : segment (row 318) 0 11=true := by decide +kernel
theorem b319_0 : segment (row 319) 0 3=true := by decide +kernel
theorem b320_0 : segment (row 320) 0 1=true := by decide +kernel
theorem b321_0 : segment (row 321) 0 1=true := by decide +kernel
theorem b322_0 : segment (row 322) 0 2=true := by decide +kernel
theorem b323_0 : segment (row 323) 0 1=true := by decide +kernel
theorem b324_0 : segment (row 324) 0 1=true := by decide +kernel

end PairBits.High.Registry.Fast
