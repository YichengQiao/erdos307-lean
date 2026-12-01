import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3566
import Erdos307.TailAudit.GridEC.R2197
import Erdos307.TailAudit.GridEC.R0491
import Erdos307.TailAudit.GridEC.R2886
import Erdos307.TailAudit.GridEC.R3359
import Erdos307.TailAudit.GridEC.R1191
import Erdos307.TailAudit.GridEC.R2586
import Erdos307.TailAudit.GridEC.R2564
import Erdos307.TailAudit.GridEC.R2035
import Erdos307.TailAudit.GridEC.R2053
import Erdos307.TailAudit.GridEC.R2124
import Erdos307.TailAudit.GridEC.R0430
import Erdos307.TailAudit.GridEC.R2959
import Erdos307.TailAudit.GridEC.R2350
import Erdos307.TailAudit.GridEC.R2115
import Erdos307.TailAudit.GridEC.R0237

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g074 : Group := ⟨[GridEC.row3566,GridEC.row2197,GridEC.row491,GridEC.row2886,GridEC.row3359,GridEC.row1191,GridEC.row2586,GridEC.row2564,GridEC.row2035,GridEC.row2053,GridEC.row2124,GridEC.row430,GridEC.row2959,GridEC.row2350,GridEC.row2115,GridEC.row237], by decide +kernel⟩

end TailCertificate.ECFamilies
