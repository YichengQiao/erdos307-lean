import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2094
import Erdos307.TailAudit.GridEC.R1457
import Erdos307.TailAudit.GridEC.R1897
import Erdos307.TailAudit.GridEC.R3567
import Erdos307.TailAudit.GridEC.R1261
import Erdos307.TailAudit.GridEC.R1123
import Erdos307.TailAudit.GridEC.R2182
import Erdos307.TailAudit.GridEC.R2513
import Erdos307.TailAudit.GridEC.R2640
import Erdos307.TailAudit.GridEC.R2745
import Erdos307.TailAudit.GridEC.R1774
import Erdos307.TailAudit.GridEC.R3396
import Erdos307.TailAudit.GridEC.R2034
import Erdos307.TailAudit.GridEC.R1195
import Erdos307.TailAudit.GridEC.R0860
import Erdos307.TailAudit.GridEC.R0434

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g048 : Group := ⟨[GridEC.row2094,GridEC.row1457,GridEC.row1897,GridEC.row3567,GridEC.row1261,GridEC.row1123,GridEC.row2182,GridEC.row2513,GridEC.row2640,GridEC.row2745,GridEC.row1774,GridEC.row3396,GridEC.row2034,GridEC.row1195,GridEC.row860,GridEC.row434], by decide +kernel⟩

end TailCertificate.ECFamilies
