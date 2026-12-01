import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2578
import Erdos307.TailAudit.GridEC.R3495
import Erdos307.TailAudit.GridEC.R0125
import Erdos307.TailAudit.GridEC.R1094
import Erdos307.TailAudit.GridEC.R2528
import Erdos307.TailAudit.GridEC.R2075
import Erdos307.TailAudit.GridEC.R1890
import Erdos307.TailAudit.GridEC.R2558
import Erdos307.TailAudit.GridEC.R1492
import Erdos307.TailAudit.GridEC.R1676
import Erdos307.TailAudit.GridEC.R2417
import Erdos307.TailAudit.GridEC.R3096
import Erdos307.TailAudit.GridEC.R0115
import Erdos307.TailAudit.GridEC.R0592
import Erdos307.TailAudit.GridEC.R1415
import Erdos307.TailAudit.GridEC.R1423

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g023 : Group := ⟨[GridEC.row2578,GridEC.row3495,GridEC.row125,GridEC.row1094,GridEC.row2528,GridEC.row2075,GridEC.row1890,GridEC.row2558,GridEC.row1492,GridEC.row1676,GridEC.row2417,GridEC.row3096,GridEC.row115,GridEC.row592,GridEC.row1415,GridEC.row1423], by decide +kernel⟩

end TailCertificate.ECFamilies
