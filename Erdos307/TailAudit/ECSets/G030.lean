import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1767
import Erdos307.TailAudit.GridEC.R3630
import Erdos307.TailAudit.GridEC.R3174
import Erdos307.TailAudit.GridEC.R3177
import Erdos307.TailAudit.GridEC.R0344
import Erdos307.TailAudit.GridEC.R2373
import Erdos307.TailAudit.GridEC.R2323
import Erdos307.TailAudit.GridEC.R3075
import Erdos307.TailAudit.GridEC.R1271
import Erdos307.TailAudit.GridEC.R0629
import Erdos307.TailAudit.GridEC.R3119
import Erdos307.TailAudit.GridEC.R2835
import Erdos307.TailAudit.GridEC.R2358
import Erdos307.TailAudit.GridEC.R0514
import Erdos307.TailAudit.GridEC.R0659
import Erdos307.TailAudit.GridEC.R2400

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g030 : Group := ⟨[GridEC.row1767,GridEC.row3630,GridEC.row3174,GridEC.row3177,GridEC.row344,GridEC.row2373,GridEC.row2323,GridEC.row3075,GridEC.row1271,GridEC.row629,GridEC.row3119,GridEC.row2835,GridEC.row2358,GridEC.row514,GridEC.row659,GridEC.row2400], by decide +kernel⟩

end TailCertificate.ECFamilies
