import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2240
import Erdos307.TailAudit.GridEC.R2547
import Erdos307.TailAudit.GridEC.R1189
import Erdos307.TailAudit.GridEC.R3378
import Erdos307.TailAudit.GridEC.R2410
import Erdos307.TailAudit.GridEC.R2331
import Erdos307.TailAudit.GridEC.R2929
import Erdos307.TailAudit.GridEC.R0154
import Erdos307.TailAudit.GridEC.R0361
import Erdos307.TailAudit.GridEC.R2232
import Erdos307.TailAudit.GridEC.R0799
import Erdos307.TailAudit.GridEC.R0319
import Erdos307.TailAudit.GridEC.R0217
import Erdos307.TailAudit.GridEC.R0837
import Erdos307.TailAudit.GridEC.R2138
import Erdos307.TailAudit.GridEC.R2847

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g031 : Group := ⟨[GridEC.row2240,GridEC.row2547,GridEC.row1189,GridEC.row3378,GridEC.row2410,GridEC.row2331,GridEC.row2929,GridEC.row154,GridEC.row361,GridEC.row2232,GridEC.row799,GridEC.row319,GridEC.row217,GridEC.row837,GridEC.row2138,GridEC.row2847], by decide +kernel⟩

end TailCertificate.ECFamilies
