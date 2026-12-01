import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0482
import Erdos307.TailAudit.GridEC.R0033
import Erdos307.TailAudit.GridEC.R2830
import Erdos307.TailAudit.GridEC.R3454
import Erdos307.TailAudit.GridEC.R2294
import Erdos307.TailAudit.GridEC.R3050
import Erdos307.TailAudit.GridEC.R0371
import Erdos307.TailAudit.GridEC.R3259
import Erdos307.TailAudit.GridEC.R3030
import Erdos307.TailAudit.GridEC.R2613
import Erdos307.TailAudit.GridEC.R2438
import Erdos307.TailAudit.GridEC.R1116
import Erdos307.TailAudit.GridEC.R1237
import Erdos307.TailAudit.GridEC.R1787
import Erdos307.TailAudit.GridEC.R0052
import Erdos307.TailAudit.GridEC.R3382

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g049 : Group := ⟨[GridEC.row482,GridEC.row33,GridEC.row2830,GridEC.row3454,GridEC.row2294,GridEC.row3050,GridEC.row371,GridEC.row3259,GridEC.row3030,GridEC.row2613,GridEC.row2438,GridEC.row1116,GridEC.row1237,GridEC.row1787,GridEC.row52,GridEC.row3382], by decide +kernel⟩

end TailCertificate.ECFamilies
