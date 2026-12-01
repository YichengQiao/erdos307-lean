import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2454
import Erdos307.TailAudit.GridEC.R2991
import Erdos307.TailAudit.GridEC.R0503
import Erdos307.TailAudit.GridEC.R0605
import Erdos307.TailAudit.GridEC.R3672
import Erdos307.TailAudit.GridEC.R3240
import Erdos307.TailAudit.GridEC.R1043
import Erdos307.TailAudit.GridEC.R1180
import Erdos307.TailAudit.GridEC.R0682
import Erdos307.TailAudit.GridEC.R2055
import Erdos307.TailAudit.GridEC.R1630
import Erdos307.TailAudit.GridEC.R0832
import Erdos307.TailAudit.GridEC.R0457
import Erdos307.TailAudit.GridEC.R3415
import Erdos307.TailAudit.GridEC.R1121
import Erdos307.TailAudit.GridEC.R0800

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g001 : Group := ⟨[GridEC.row2454,GridEC.row2991,GridEC.row503,GridEC.row605,GridEC.row3672,GridEC.row3240,GridEC.row1043,GridEC.row1180,GridEC.row682,GridEC.row2055,GridEC.row1630,GridEC.row832,GridEC.row457,GridEC.row3415,GridEC.row1121,GridEC.row800], by decide +kernel⟩

end TailCertificate.ECFamilies
