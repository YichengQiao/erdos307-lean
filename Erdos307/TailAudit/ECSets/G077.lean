import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3035
import Erdos307.TailAudit.GridEC.R2045
import Erdos307.TailAudit.GridEC.R0630
import Erdos307.TailAudit.GridEC.R2343
import Erdos307.TailAudit.GridEC.R2550
import Erdos307.TailAudit.GridEC.R0380
import Erdos307.TailAudit.GridEC.R0249
import Erdos307.TailAudit.GridEC.R3488
import Erdos307.TailAudit.GridEC.R2782
import Erdos307.TailAudit.GridEC.R3322
import Erdos307.TailAudit.GridEC.R3369
import Erdos307.TailAudit.GridEC.R1250
import Erdos307.TailAudit.GridEC.R2746
import Erdos307.TailAudit.GridEC.R1525
import Erdos307.TailAudit.GridEC.R2352
import Erdos307.TailAudit.GridEC.R1221

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g077 : Group := ⟨[GridEC.row3035,GridEC.row2045,GridEC.row630,GridEC.row2343,GridEC.row2550,GridEC.row380,GridEC.row249,GridEC.row3488,GridEC.row2782,GridEC.row3322,GridEC.row3369,GridEC.row1250,GridEC.row2746,GridEC.row1525,GridEC.row2352,GridEC.row1221], by decide +kernel⟩

end TailCertificate.ECFamilies
