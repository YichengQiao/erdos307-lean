import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3460
import Erdos307.TailAudit.GridEC.R1854
import Erdos307.TailAudit.GridEC.R0991
import Erdos307.TailAudit.GridEC.R0688
import Erdos307.TailAudit.GridEC.R1368
import Erdos307.TailAudit.GridEC.R1768
import Erdos307.TailAudit.GridEC.R1851
import Erdos307.TailAudit.GridEC.R2616
import Erdos307.TailAudit.GridEC.R0695
import Erdos307.TailAudit.GridEC.R1065
import Erdos307.TailAudit.GridEC.R2597
import Erdos307.TailAudit.GridEC.R3299
import Erdos307.TailAudit.GridEC.R0516
import Erdos307.TailAudit.GridEC.R2648
import Erdos307.TailAudit.GridEC.R1362
import Erdos307.TailAudit.GridEC.R1962

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g022 : Group := ⟨[GridEC.row3460,GridEC.row1854,GridEC.row991,GridEC.row688,GridEC.row1368,GridEC.row1768,GridEC.row1851,GridEC.row2616,GridEC.row695,GridEC.row1065,GridEC.row2597,GridEC.row3299,GridEC.row516,GridEC.row2648,GridEC.row1362,GridEC.row1962], by decide +kernel⟩

end TailCertificate.ECFamilies
