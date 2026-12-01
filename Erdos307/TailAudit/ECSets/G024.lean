import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2747
import Erdos307.TailAudit.GridEC.R2508
import Erdos307.TailAudit.GridEC.R3578
import Erdos307.TailAudit.GridEC.R2459
import Erdos307.TailAudit.GridEC.R1819
import Erdos307.TailAudit.GridEC.R3190
import Erdos307.TailAudit.GridEC.R1954
import Erdos307.TailAudit.GridEC.R1971
import Erdos307.TailAudit.GridEC.R0180
import Erdos307.TailAudit.GridEC.R1073
import Erdos307.TailAudit.GridEC.R2541
import Erdos307.TailAudit.GridEC.R2907
import Erdos307.TailAudit.GridEC.R1717
import Erdos307.TailAudit.GridEC.R1202
import Erdos307.TailAudit.GridEC.R3424
import Erdos307.TailAudit.GridEC.R0878

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g024 : Group := ⟨[GridEC.row2747,GridEC.row2508,GridEC.row3578,GridEC.row2459,GridEC.row1819,GridEC.row3190,GridEC.row1954,GridEC.row1971,GridEC.row180,GridEC.row1073,GridEC.row2541,GridEC.row2907,GridEC.row1717,GridEC.row1202,GridEC.row3424,GridEC.row878], by decide +kernel⟩

end TailCertificate.ECFamilies
