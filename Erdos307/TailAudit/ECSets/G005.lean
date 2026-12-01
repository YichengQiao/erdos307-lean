import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2511
import Erdos307.TailAudit.GridEC.R1125
import Erdos307.TailAudit.GridEC.R0326
import Erdos307.TailAudit.GridEC.R0680
import Erdos307.TailAudit.GridEC.R1391
import Erdos307.TailAudit.GridEC.R3184
import Erdos307.TailAudit.GridEC.R3564
import Erdos307.TailAudit.GridEC.R2562
import Erdos307.TailAudit.GridEC.R2702
import Erdos307.TailAudit.GridEC.R3509
import Erdos307.TailAudit.GridEC.R1105
import Erdos307.TailAudit.GridEC.R1602
import Erdos307.TailAudit.GridEC.R2357
import Erdos307.TailAudit.GridEC.R3320
import Erdos307.TailAudit.GridEC.R0628
import Erdos307.TailAudit.GridEC.R2450

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g005 : Group := ⟨[GridEC.row2511,GridEC.row1125,GridEC.row326,GridEC.row680,GridEC.row1391,GridEC.row3184,GridEC.row3564,GridEC.row2562,GridEC.row2702,GridEC.row3509,GridEC.row1105,GridEC.row1602,GridEC.row2357,GridEC.row3320,GridEC.row628,GridEC.row2450], by decide +kernel⟩

end TailCertificate.ECFamilies
