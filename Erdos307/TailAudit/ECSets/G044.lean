import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3041
import Erdos307.TailAudit.GridEC.R0381
import Erdos307.TailAudit.GridEC.R1853
import Erdos307.TailAudit.GridEC.R2268
import Erdos307.TailAudit.GridEC.R3151
import Erdos307.TailAudit.GridEC.R3639
import Erdos307.TailAudit.GridEC.R0108
import Erdos307.TailAudit.GridEC.R1141
import Erdos307.TailAudit.GridEC.R2761
import Erdos307.TailAudit.GridEC.R0620
import Erdos307.TailAudit.GridEC.R1275
import Erdos307.TailAudit.GridEC.R0199
import Erdos307.TailAudit.GridEC.R0366
import Erdos307.TailAudit.GridEC.R1420
import Erdos307.TailAudit.GridEC.R0228
import Erdos307.TailAudit.GridEC.R2589

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g044 : Group := ⟨[GridEC.row3041,GridEC.row381,GridEC.row1853,GridEC.row2268,GridEC.row3151,GridEC.row3639,GridEC.row108,GridEC.row1141,GridEC.row2761,GridEC.row620,GridEC.row1275,GridEC.row199,GridEC.row366,GridEC.row1420,GridEC.row228,GridEC.row2589], by decide +kernel⟩

end TailCertificate.ECFamilies
