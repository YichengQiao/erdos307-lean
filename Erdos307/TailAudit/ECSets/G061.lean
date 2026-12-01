import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0747
import Erdos307.TailAudit.GridEC.R2220
import Erdos307.TailAudit.GridEC.R2969
import Erdos307.TailAudit.GridEC.R1163
import Erdos307.TailAudit.GridEC.R1712
import Erdos307.TailAudit.GridEC.R3171
import Erdos307.TailAudit.GridEC.R1441
import Erdos307.TailAudit.GridEC.R3447
import Erdos307.TailAudit.GridEC.R3437
import Erdos307.TailAudit.GridEC.R0272
import Erdos307.TailAudit.GridEC.R2133
import Erdos307.TailAudit.GridEC.R2067
import Erdos307.TailAudit.GridEC.R2308
import Erdos307.TailAudit.GridEC.R1818
import Erdos307.TailAudit.GridEC.R0153
import Erdos307.TailAudit.GridEC.R3133

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g061 : Group := ⟨[GridEC.row747,GridEC.row2220,GridEC.row2969,GridEC.row1163,GridEC.row1712,GridEC.row3171,GridEC.row1441,GridEC.row3447,GridEC.row3437,GridEC.row272,GridEC.row2133,GridEC.row2067,GridEC.row2308,GridEC.row1818,GridEC.row153,GridEC.row3133], by decide +kernel⟩

end TailCertificate.ECFamilies
