import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0499
import Erdos307.TailAudit.GridEC.R1204
import Erdos307.TailAudit.GridEC.R1970
import Erdos307.TailAudit.GridEC.R0586
import Erdos307.TailAudit.GridEC.R1305
import Erdos307.TailAudit.GridEC.R2852
import Erdos307.TailAudit.GridEC.R2072
import Erdos307.TailAudit.GridEC.R2621
import Erdos307.TailAudit.GridEC.R0534
import Erdos307.TailAudit.GridEC.R0024
import Erdos307.TailAudit.GridEC.R1611
import Erdos307.TailAudit.GridEC.R3414
import Erdos307.TailAudit.GridEC.R3077
import Erdos307.TailAudit.GridEC.R2813
import Erdos307.TailAudit.GridEC.R0210
import Erdos307.TailAudit.GridEC.R1274

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g002 : Group := ⟨[GridEC.row499,GridEC.row1204,GridEC.row1970,GridEC.row586,GridEC.row1305,GridEC.row2852,GridEC.row2072,GridEC.row2621,GridEC.row534,GridEC.row24,GridEC.row1611,GridEC.row3414,GridEC.row3077,GridEC.row2813,GridEC.row210,GridEC.row1274], by decide +kernel⟩

end TailCertificate.ECFamilies
