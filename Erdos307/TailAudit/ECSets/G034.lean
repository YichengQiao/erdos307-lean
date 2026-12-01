import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1815
import Erdos307.TailAudit.GridEC.R1935
import Erdos307.TailAudit.GridEC.R1448
import Erdos307.TailAudit.GridEC.R2895
import Erdos307.TailAudit.GridEC.R3498
import Erdos307.TailAudit.GridEC.R0084
import Erdos307.TailAudit.GridEC.R3222
import Erdos307.TailAudit.GridEC.R3246
import Erdos307.TailAudit.GridEC.R3521
import Erdos307.TailAudit.GridEC.R0336
import Erdos307.TailAudit.GridEC.R0358
import Erdos307.TailAudit.GridEC.R0474
import Erdos307.TailAudit.GridEC.R1644
import Erdos307.TailAudit.GridEC.R2896
import Erdos307.TailAudit.GridEC.R2795
import Erdos307.TailAudit.GridEC.R2121

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g034 : Group := ⟨[GridEC.row1815,GridEC.row1935,GridEC.row1448,GridEC.row2895,GridEC.row3498,GridEC.row84,GridEC.row3222,GridEC.row3246,GridEC.row3521,GridEC.row336,GridEC.row358,GridEC.row474,GridEC.row1644,GridEC.row2896,GridEC.row2795,GridEC.row2121], by decide +kernel⟩

end TailCertificate.ECFamilies
