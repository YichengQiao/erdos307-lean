import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3607
import Erdos307.TailAudit.GridEC.R3381
import Erdos307.TailAudit.GridEC.R0807
import Erdos307.TailAudit.GridEC.R2999
import Erdos307.TailAudit.GridEC.R1677
import Erdos307.TailAudit.GridEC.R2590
import Erdos307.TailAudit.GridEC.R2663
import Erdos307.TailAudit.GridEC.R0225
import Erdos307.TailAudit.GridEC.R2031
import Erdos307.TailAudit.GridEC.R2063
import Erdos307.TailAudit.GridEC.R2510
import Erdos307.TailAudit.GridEC.R1530
import Erdos307.TailAudit.GridEC.R2241
import Erdos307.TailAudit.GridEC.R0748
import Erdos307.TailAudit.GridEC.R1733
import Erdos307.TailAudit.GridEC.R2892

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g071 : Group := ⟨[GridEC.row3607,GridEC.row3381,GridEC.row807,GridEC.row2999,GridEC.row1677,GridEC.row2590,GridEC.row2663,GridEC.row225,GridEC.row2031,GridEC.row2063,GridEC.row2510,GridEC.row1530,GridEC.row2241,GridEC.row748,GridEC.row1733,GridEC.row2892], by decide +kernel⟩

end TailCertificate.ECFamilies
