import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1575
import Erdos307.TailAudit.GridEC.R1192
import Erdos307.TailAudit.GridEC.R3377
import Erdos307.TailAudit.GridEC.R1042
import Erdos307.TailAudit.GridEC.R2424
import Erdos307.TailAudit.GridEC.R2854
import Erdos307.TailAudit.GridEC.R2690
import Erdos307.TailAudit.GridEC.R3297
import Erdos307.TailAudit.GridEC.R2279
import Erdos307.TailAudit.GridEC.R3121
import Erdos307.TailAudit.GridEC.R3603
import Erdos307.TailAudit.GridEC.R2812
import Erdos307.TailAudit.GridEC.R3302
import Erdos307.TailAudit.GridEC.R2251
import Erdos307.TailAudit.GridEC.R2772
import Erdos307.TailAudit.GridEC.R3200

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g068 : Group := ⟨[GridEC.row1575,GridEC.row1192,GridEC.row3377,GridEC.row1042,GridEC.row2424,GridEC.row2854,GridEC.row2690,GridEC.row3297,GridEC.row2279,GridEC.row3121,GridEC.row3603,GridEC.row2812,GridEC.row3302,GridEC.row2251,GridEC.row2772,GridEC.row3200], by decide +kernel⟩

end TailCertificate.ECFamilies
