import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0255
import Erdos307.TailAudit.GridEC.R0042
import Erdos307.TailAudit.GridEC.R1083
import Erdos307.TailAudit.GridEC.R2723
import Erdos307.TailAudit.GridEC.R3278
import Erdos307.TailAudit.GridEC.R3036
import Erdos307.TailAudit.GridEC.R1436
import Erdos307.TailAudit.GridEC.R2979
import Erdos307.TailAudit.GridEC.R1398
import Erdos307.TailAudit.GridEC.R2608
import Erdos307.TailAudit.GridEC.R1222
import Erdos307.TailAudit.GridEC.R1370
import Erdos307.TailAudit.GridEC.R3421
import Erdos307.TailAudit.GridEC.R2198
import Erdos307.TailAudit.GridEC.R2577
import Erdos307.TailAudit.GridEC.R2876

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g009 : Group := ⟨[GridEC.row255,GridEC.row42,GridEC.row1083,GridEC.row2723,GridEC.row3278,GridEC.row3036,GridEC.row1436,GridEC.row2979,GridEC.row1398,GridEC.row2608,GridEC.row1222,GridEC.row1370,GridEC.row3421,GridEC.row2198,GridEC.row2577,GridEC.row2876], by decide +kernel⟩

end TailCertificate.ECFamilies
