import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2872
import Erdos307.TailAudit.GridEC.R1234
import Erdos307.TailAudit.GridEC.R2790
import Erdos307.TailAudit.GridEC.R0431
import Erdos307.TailAudit.GridEC.R1178
import Erdos307.TailAudit.GridEC.R2735
import Erdos307.TailAudit.GridEC.R1802
import Erdos307.TailAudit.GridEC.R2507
import Erdos307.TailAudit.GridEC.R1306
import Erdos307.TailAudit.GridEC.R3393
import Erdos307.TailAudit.GridEC.R1509
import Erdos307.TailAudit.GridEC.R1291
import Erdos307.TailAudit.GridEC.R3606
import Erdos307.TailAudit.GridEC.R3037
import Erdos307.TailAudit.GridEC.R2432
import Erdos307.TailAudit.GridEC.R0988

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g060 : Group := ⟨[GridEC.row2872,GridEC.row1234,GridEC.row2790,GridEC.row431,GridEC.row1178,GridEC.row2735,GridEC.row1802,GridEC.row2507,GridEC.row1306,GridEC.row3393,GridEC.row1509,GridEC.row1291,GridEC.row3606,GridEC.row3037,GridEC.row2432,GridEC.row988], by decide +kernel⟩

end TailCertificate.ECFamilies
