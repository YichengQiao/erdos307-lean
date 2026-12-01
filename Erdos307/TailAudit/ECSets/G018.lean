import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2260
import Erdos307.TailAudit.GridEC.R1703
import Erdos307.TailAudit.GridEC.R0211
import Erdos307.TailAudit.GridEC.R1401
import Erdos307.TailAudit.GridEC.R2478
import Erdos307.TailAudit.GridEC.R3573
import Erdos307.TailAudit.GridEC.R1827
import Erdos307.TailAudit.GridEC.R3439
import Erdos307.TailAudit.GridEC.R3375
import Erdos307.TailAudit.GridEC.R3118
import Erdos307.TailAudit.GridEC.R1297
import Erdos307.TailAudit.GridEC.R0301
import Erdos307.TailAudit.GridEC.R1919
import Erdos307.TailAudit.GridEC.R1106
import Erdos307.TailAudit.GridEC.R0489
import Erdos307.TailAudit.GridEC.R0529

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g018 : Group := ⟨[GridEC.row2260,GridEC.row1703,GridEC.row211,GridEC.row1401,GridEC.row2478,GridEC.row3573,GridEC.row1827,GridEC.row3439,GridEC.row3375,GridEC.row3118,GridEC.row1297,GridEC.row301,GridEC.row1919,GridEC.row1106,GridEC.row489,GridEC.row529], by decide +kernel⟩

end TailCertificate.ECFamilies
