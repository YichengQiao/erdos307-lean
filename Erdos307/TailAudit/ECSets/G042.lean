import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2669
import Erdos307.TailAudit.GridEC.R3341
import Erdos307.TailAudit.GridEC.R0141
import Erdos307.TailAudit.GridEC.R1636
import Erdos307.TailAudit.GridEC.R1160
import Erdos307.TailAudit.GridEC.R2371
import Erdos307.TailAudit.GridEC.R1087
import Erdos307.TailAudit.GridEC.R3093
import Erdos307.TailAudit.GridEC.R3247
import Erdos307.TailAudit.GridEC.R2472
import Erdos307.TailAudit.GridEC.R2716
import Erdos307.TailAudit.GridEC.R0716
import Erdos307.TailAudit.GridEC.R2559
import Erdos307.TailAudit.GridEC.R2266
import Erdos307.TailAudit.GridEC.R0086
import Erdos307.TailAudit.GridEC.R1643

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g042 : Group := ⟨[GridEC.row2669,GridEC.row3341,GridEC.row141,GridEC.row1636,GridEC.row1160,GridEC.row2371,GridEC.row1087,GridEC.row3093,GridEC.row3247,GridEC.row2472,GridEC.row2716,GridEC.row716,GridEC.row2559,GridEC.row2266,GridEC.row86,GridEC.row1643], by decide +kernel⟩

end TailCertificate.ECFamilies
