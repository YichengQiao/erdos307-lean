import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2395
import Erdos307.TailAudit.GridEC.R3418
import Erdos307.TailAudit.GridEC.R0193
import Erdos307.TailAudit.GridEC.R1846
import Erdos307.TailAudit.GridEC.R0579
import Erdos307.TailAudit.GridEC.R3583
import Erdos307.TailAudit.GridEC.R0976
import Erdos307.TailAudit.GridEC.R2922
import Erdos307.TailAudit.GridEC.R0051
import Erdos307.TailAudit.GridEC.R3477
import Erdos307.TailAudit.GridEC.R2768
import Erdos307.TailAudit.GridEC.R0186
import Erdos307.TailAudit.GridEC.R2099
import Erdos307.TailAudit.GridEC.R3420
import Erdos307.TailAudit.GridEC.R3284
import Erdos307.TailAudit.GridEC.R3076

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g041 : Group := ⟨[GridEC.row2395,GridEC.row3418,GridEC.row193,GridEC.row1846,GridEC.row579,GridEC.row3583,GridEC.row976,GridEC.row2922,GridEC.row51,GridEC.row3477,GridEC.row2768,GridEC.row186,GridEC.row2099,GridEC.row3420,GridEC.row3284,GridEC.row3076], by decide +kernel⟩

end TailCertificate.ECFamilies
