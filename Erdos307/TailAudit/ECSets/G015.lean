import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2774
import Erdos307.TailAudit.GridEC.R2052
import Erdos307.TailAudit.GridEC.R0129
import Erdos307.TailAudit.GridEC.R0673
import Erdos307.TailAudit.GridEC.R2391
import Erdos307.TailAudit.GridEC.R3188
import Erdos307.TailAudit.GridEC.R2235
import Erdos307.TailAudit.GridEC.R3079
import Erdos307.TailAudit.GridEC.R3692
import Erdos307.TailAudit.GridEC.R1358
import Erdos307.TailAudit.GridEC.R3614
import Erdos307.TailAudit.GridEC.R0732
import Erdos307.TailAudit.GridEC.R1809
import Erdos307.TailAudit.GridEC.R2141
import Erdos307.TailAudit.GridEC.R0182
import Erdos307.TailAudit.GridEC.R2509

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g015 : Group := ⟨[GridEC.row2774,GridEC.row2052,GridEC.row129,GridEC.row673,GridEC.row2391,GridEC.row3188,GridEC.row2235,GridEC.row3079,GridEC.row3692,GridEC.row1358,GridEC.row3614,GridEC.row732,GridEC.row1809,GridEC.row2141,GridEC.row182,GridEC.row2509], by decide +kernel⟩

end TailCertificate.ECFamilies
