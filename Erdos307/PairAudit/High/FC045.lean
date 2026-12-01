import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b231_0 : segment (row 231) 0 5=true := by decide +kernel
theorem b232_0 : segment (row 232) 0 1=true := by decide +kernel
theorem b233_0 : segment (row 233) 0 2=true := by decide +kernel
theorem b234_0 : segment (row 234) 0 1=true := by decide +kernel
theorem b235_0 : segment (row 235) 0 1=true := by decide +kernel
theorem b236_0 : segment (row 236) 0 1=true := by decide +kernel
theorem b237_0 : segment (row 237) 0 1=true := by decide +kernel
theorem b238_0 : segment (row 238) 0 1=true := by decide +kernel
theorem b239_0 : segment (row 239) 0 16=true := by decide +kernel
theorem b239_16 : segment (row 239) 16 16=true := by decide +kernel

end PairBits.High.Registry.Fast
