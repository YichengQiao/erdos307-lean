import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b720_0 : segment (row 720) 0 15=true := by decide +kernel
theorem b721_0 : segment (row 721) 0 2=true := by decide +kernel
theorem b722_0 : segment (row 722) 0 7=true := by decide +kernel
theorem b723_0 : segment (row 723) 0 2=true := by decide +kernel
theorem b724_0 : segment (row 724) 0 16=true := by decide +kernel
theorem b724_16 : segment (row 724) 16 5=true := by decide +kernel
theorem b725_0 : segment (row 725) 0 1=true := by decide +kernel

end PairBits.High.Registry.Fast
