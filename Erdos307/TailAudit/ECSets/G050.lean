import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2058
import Erdos307.TailAudit.GridEC.R3534
import Erdos307.TailAudit.GridEC.R1138
import Erdos307.TailAudit.GridEC.R1444
import Erdos307.TailAudit.GridEC.R2262
import Erdos307.TailAudit.GridEC.R0848
import Erdos307.TailAudit.GridEC.R2084
import Erdos307.TailAudit.GridEC.R3599
import Erdos307.TailAudit.GridEC.R2095
import Erdos307.TailAudit.GridEC.R1528
import Erdos307.TailAudit.GridEC.R1051
import Erdos307.TailAudit.GridEC.R3131
import Erdos307.TailAudit.GridEC.R0703
import Erdos307.TailAudit.GridEC.R0585
import Erdos307.TailAudit.GridEC.R1792
import Erdos307.TailAudit.GridEC.R2302

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g050 : Group := ⟨[GridEC.row2058,GridEC.row3534,GridEC.row1138,GridEC.row1444,GridEC.row2262,GridEC.row848,GridEC.row2084,GridEC.row3599,GridEC.row2095,GridEC.row1528,GridEC.row1051,GridEC.row3131,GridEC.row703,GridEC.row585,GridEC.row1792,GridEC.row2302], by decide +kernel⟩

end TailCertificate.ECFamilies
