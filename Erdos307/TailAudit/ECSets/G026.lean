import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2224
import Erdos307.TailAudit.GridEC.R0901
import Erdos307.TailAudit.GridEC.R0467
import Erdos307.TailAudit.GridEC.R2463
import Erdos307.TailAudit.GridEC.R2653
import Erdos307.TailAudit.GridEC.R3687
import Erdos307.TailAudit.GridEC.R2436
import Erdos307.TailAudit.GridEC.R1109
import Erdos307.TailAudit.GridEC.R1745
import Erdos307.TailAudit.GridEC.R0664
import Erdos307.TailAudit.GridEC.R1766
import Erdos307.TailAudit.GridEC.R2685
import Erdos307.TailAudit.GridEC.R2375
import Erdos307.TailAudit.GridEC.R3475
import Erdos307.TailAudit.GridEC.R0617
import Erdos307.TailAudit.GridEC.R0672

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g026 : Group := ⟨[GridEC.row2224,GridEC.row901,GridEC.row467,GridEC.row2463,GridEC.row2653,GridEC.row3687,GridEC.row2436,GridEC.row1109,GridEC.row1745,GridEC.row664,GridEC.row1766,GridEC.row2685,GridEC.row2375,GridEC.row3475,GridEC.row617,GridEC.row672], by decide +kernel⟩

end TailCertificate.ECFamilies
