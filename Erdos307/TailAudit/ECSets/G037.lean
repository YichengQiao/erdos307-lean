import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0697
import Erdos307.TailAudit.GridEC.R3213
import Erdos307.TailAudit.GridEC.R2486
import Erdos307.TailAudit.GridEC.R3197
import Erdos307.TailAudit.GridEC.R1736
import Erdos307.TailAudit.GridEC.R0097
import Erdos307.TailAudit.GridEC.R0318
import Erdos307.TailAudit.GridEC.R0443
import Erdos307.TailAudit.GridEC.R0665
import Erdos307.TailAudit.GridEC.R3362
import Erdos307.TailAudit.GridEC.R0190
import Erdos307.TailAudit.GridEC.R0612
import Erdos307.TailAudit.GridEC.R1777
import Erdos307.TailAudit.GridEC.R1934
import Erdos307.TailAudit.GridEC.R2947
import Erdos307.TailAudit.GridEC.R2488

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g037 : Group := ⟨[GridEC.row697,GridEC.row3213,GridEC.row2486,GridEC.row3197,GridEC.row1736,GridEC.row97,GridEC.row318,GridEC.row443,GridEC.row665,GridEC.row3362,GridEC.row190,GridEC.row612,GridEC.row1777,GridEC.row1934,GridEC.row2947,GridEC.row2488], by decide +kernel⟩

end TailCertificate.ECFamilies
