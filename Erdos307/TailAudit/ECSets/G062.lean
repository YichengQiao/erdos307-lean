import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0649
import Erdos307.TailAudit.GridEC.R3250
import Erdos307.TailAudit.GridEC.R2684
import Erdos307.TailAudit.GridEC.R2540
import Erdos307.TailAudit.GridEC.R1814
import Erdos307.TailAudit.GridEC.R3059
import Erdos307.TailAudit.GridEC.R3582
import Erdos307.TailAudit.GridEC.R3313
import Erdos307.TailAudit.GridEC.R2366
import Erdos307.TailAudit.GridEC.R0304
import Erdos307.TailAudit.GridEC.R0012
import Erdos307.TailAudit.GridEC.R2990
import Erdos307.TailAudit.GridEC.R3430
import Erdos307.TailAudit.GridEC.R0576
import Erdos307.TailAudit.GridEC.R3542
import Erdos307.TailAudit.GridEC.R3324

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g062 : Group := ⟨[GridEC.row649,GridEC.row3250,GridEC.row2684,GridEC.row2540,GridEC.row1814,GridEC.row3059,GridEC.row3582,GridEC.row3313,GridEC.row2366,GridEC.row304,GridEC.row12,GridEC.row2990,GridEC.row3430,GridEC.row576,GridEC.row3542,GridEC.row3324], by decide +kernel⟩

end TailCertificate.ECFamilies
