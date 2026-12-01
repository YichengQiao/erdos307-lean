import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2915
import Erdos307.TailAudit.GridEC.R2767
import Erdos307.TailAudit.GridEC.R1102
import Erdos307.TailAudit.GridEC.R2881
import Erdos307.TailAudit.GridEC.R2264
import Erdos307.TailAudit.GridEC.R2538
import Erdos307.TailAudit.GridEC.R3490
import Erdos307.TailAudit.GridEC.R0162
import Erdos307.TailAudit.GridEC.R2884
import Erdos307.TailAudit.GridEC.R2720
import Erdos307.TailAudit.GridEC.R1639
import Erdos307.TailAudit.GridEC.R2387
import Erdos307.TailAudit.GridEC.R1429
import Erdos307.TailAudit.GridEC.R2751
import Erdos307.TailAudit.GridEC.R1347
import Erdos307.TailAudit.GridEC.R2231

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g040 : Group := ⟨[GridEC.row2915,GridEC.row2767,GridEC.row1102,GridEC.row2881,GridEC.row2264,GridEC.row2538,GridEC.row3490,GridEC.row162,GridEC.row2884,GridEC.row2720,GridEC.row1639,GridEC.row2387,GridEC.row1429,GridEC.row2751,GridEC.row1347,GridEC.row2231], by decide +kernel⟩

end TailCertificate.ECFamilies
