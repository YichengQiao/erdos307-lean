import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1992
import Erdos307.TailAudit.GridEC.R3455
import Erdos307.TailAudit.GridEC.R0260
import Erdos307.TailAudit.GridEC.R3448
import Erdos307.TailAudit.GridEC.R2744
import Erdos307.TailAudit.GridEC.R3423
import Erdos307.TailAudit.GridEC.R2422
import Erdos307.TailAudit.GridEC.R0907
import Erdos307.TailAudit.GridEC.R3434
import Erdos307.TailAudit.GridEC.R3677
import Erdos307.TailAudit.GridEC.R1170
import Erdos307.TailAudit.GridEC.R3469
import Erdos307.TailAudit.GridEC.R1438
import Erdos307.TailAudit.GridEC.R2534
import Erdos307.TailAudit.GridEC.R2050
import Erdos307.TailAudit.GridEC.R2178

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g070 : Group := ⟨[GridEC.row1992,GridEC.row3455,GridEC.row260,GridEC.row3448,GridEC.row2744,GridEC.row3423,GridEC.row2422,GridEC.row907,GridEC.row3434,GridEC.row3677,GridEC.row1170,GridEC.row3469,GridEC.row1438,GridEC.row2534,GridEC.row2050,GridEC.row2178], by decide +kernel⟩

end TailCertificate.ECFamilies
