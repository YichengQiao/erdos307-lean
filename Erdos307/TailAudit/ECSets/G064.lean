import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2297
import Erdos307.TailAudit.GridEC.R0795
import Erdos307.TailAudit.GridEC.R2470
import Erdos307.TailAudit.GridEC.R0690
import Erdos307.TailAudit.GridEC.R2256
import Erdos307.TailAudit.GridEC.R1619
import Erdos307.TailAudit.GridEC.R0362
import Erdos307.TailAudit.GridEC.R2799
import Erdos307.TailAudit.GridEC.R3486
import Erdos307.TailAudit.GridEC.R3303
import Erdos307.TailAudit.GridEC.R1132
import Erdos307.TailAudit.GridEC.R1336
import Erdos307.TailAudit.GridEC.R2404
import Erdos307.TailAudit.GridEC.R2028
import Erdos307.TailAudit.GridEC.R1800
import Erdos307.TailAudit.GridEC.R2071

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g064 : Group := ⟨[GridEC.row2297,GridEC.row795,GridEC.row2470,GridEC.row690,GridEC.row2256,GridEC.row1619,GridEC.row362,GridEC.row2799,GridEC.row3486,GridEC.row3303,GridEC.row1132,GridEC.row1336,GridEC.row2404,GridEC.row2028,GridEC.row1800,GridEC.row2071], by decide +kernel⟩

end TailCertificate.ECFamilies
