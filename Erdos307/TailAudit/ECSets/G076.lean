import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2731
import Erdos307.TailAudit.GridEC.R1729
import Erdos307.TailAudit.GridEC.R1011
import Erdos307.TailAudit.GridEC.R1075
import Erdos307.TailAudit.GridEC.R0929
import Erdos307.TailAudit.GridEC.R3216
import Erdos307.TailAudit.GridEC.R2466
import Erdos307.TailAudit.GridEC.R3438
import Erdos307.TailAudit.GridEC.R0954
import Erdos307.TailAudit.GridEC.R2894
import Erdos307.TailAudit.GridEC.R3160
import Erdos307.TailAudit.GridEC.R0064
import Erdos307.TailAudit.GridEC.R1088
import Erdos307.TailAudit.GridEC.R3175
import Erdos307.TailAudit.GridEC.R0196
import Erdos307.TailAudit.GridEC.R1226

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g076 : Group := ⟨[GridEC.row2731,GridEC.row1729,GridEC.row1011,GridEC.row1075,GridEC.row929,GridEC.row3216,GridEC.row2466,GridEC.row3438,GridEC.row954,GridEC.row2894,GridEC.row3160,GridEC.row64,GridEC.row1088,GridEC.row3175,GridEC.row196,GridEC.row1226], by decide +kernel⟩

end TailCertificate.ECFamilies
