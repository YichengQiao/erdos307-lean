import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2185
import Erdos307.TailAudit.GridEC.R0018
import Erdos307.TailAudit.GridEC.R0963
import Erdos307.TailAudit.GridEC.R1833
import Erdos307.TailAudit.GridEC.R3506
import Erdos307.TailAudit.GridEC.R0942
import Erdos307.TailAudit.GridEC.R1233
import Erdos307.TailAudit.GridEC.R1344
import Erdos307.TailAudit.GridEC.R1750
import Erdos307.TailAudit.GridEC.R3318
import Erdos307.TailAudit.GridEC.R2656
import Erdos307.TailAudit.GridEC.R2569
import Erdos307.TailAudit.GridEC.R3658
import Erdos307.TailAudit.GridEC.R2234
import Erdos307.TailAudit.GridEC.R2293
import Erdos307.TailAudit.GridEC.R1616

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g065 : Group := ⟨[GridEC.row2185,GridEC.row18,GridEC.row963,GridEC.row1833,GridEC.row3506,GridEC.row942,GridEC.row1233,GridEC.row1344,GridEC.row1750,GridEC.row3318,GridEC.row2656,GridEC.row2569,GridEC.row3658,GridEC.row2234,GridEC.row2293,GridEC.row1616], by decide +kernel⟩

end TailCertificate.ECFamilies
