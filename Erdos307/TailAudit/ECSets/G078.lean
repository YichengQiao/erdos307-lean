import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2525
import Erdos307.TailAudit.GridEC.R2893
import Erdos307.TailAudit.GridEC.R1153
import Erdos307.TailAudit.GridEC.R0095
import Erdos307.TailAudit.GridEC.R1015
import Erdos307.TailAudit.GridEC.R2789
import Erdos307.TailAudit.GridEC.R2846
import Erdos307.TailAudit.GridEC.R0877
import Erdos307.TailAudit.GridEC.R1218
import Erdos307.TailAudit.GridEC.R3532
import Erdos307.TailAudit.GridEC.R3326
import Erdos307.TailAudit.GridEC.R3281
import Erdos307.TailAudit.GridEC.R3491
import Erdos307.TailAudit.GridEC.R2315
import Erdos307.TailAudit.GridEC.R3253
import Erdos307.TailAudit.GridEC.R1661

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g078 : Group := ⟨[GridEC.row2525,GridEC.row2893,GridEC.row1153,GridEC.row95,GridEC.row1015,GridEC.row2789,GridEC.row2846,GridEC.row877,GridEC.row1218,GridEC.row3532,GridEC.row3326,GridEC.row3281,GridEC.row3491,GridEC.row2315,GridEC.row3253,GridEC.row1661], by decide +kernel⟩

end TailCertificate.ECFamilies
