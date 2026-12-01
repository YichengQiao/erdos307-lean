import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0109
import Erdos307.TailAudit.GridEC.R1313
import Erdos307.TailAudit.GridEC.R2388
import Erdos307.TailAudit.GridEC.R2750
import Erdos307.TailAudit.GridEC.R2500
import Erdos307.TailAudit.GridEC.R0245
import Erdos307.TailAudit.GridEC.R0041
import Erdos307.TailAudit.GridEC.R0139
import Erdos307.TailAudit.GridEC.R1727
import Erdos307.TailAudit.GridEC.R2467
import Erdos307.TailAudit.GridEC.R1710
import Erdos307.TailAudit.GridEC.R0311
import Erdos307.TailAudit.GridEC.R2164
import Erdos307.TailAudit.GridEC.R3049
import Erdos307.TailAudit.GridEC.R2919
import Erdos307.TailAudit.GridEC.R0090

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g053 : Group := ⟨[GridEC.row109,GridEC.row1313,GridEC.row2388,GridEC.row2750,GridEC.row2500,GridEC.row245,GridEC.row41,GridEC.row139,GridEC.row1727,GridEC.row2467,GridEC.row1710,GridEC.row311,GridEC.row2164,GridEC.row3049,GridEC.row2919,GridEC.row90], by decide +kernel⟩

end TailCertificate.ECFamilies
