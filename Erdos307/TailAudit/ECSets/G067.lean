import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3597
import Erdos307.TailAudit.GridEC.R1678
import Erdos307.TailAudit.GridEC.R1973
import Erdos307.TailAudit.GridEC.R2880
import Erdos307.TailAudit.GridEC.R0374
import Erdos307.TailAudit.GridEC.R3323
import Erdos307.TailAudit.GridEC.R0081
import Erdos307.TailAudit.GridEC.R1373
import Erdos307.TailAudit.GridEC.R1380
import Erdos307.TailAudit.GridEC.R0971
import Erdos307.TailAudit.GridEC.R0364
import Erdos307.TailAudit.GridEC.R1510
import Erdos307.TailAudit.GridEC.R3649
import Erdos307.TailAudit.GridEC.R2062
import Erdos307.TailAudit.GridEC.R3148
import Erdos307.TailAudit.GridEC.R2180

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g067 : Group := ⟨[GridEC.row3597,GridEC.row1678,GridEC.row1973,GridEC.row2880,GridEC.row374,GridEC.row3323,GridEC.row81,GridEC.row1373,GridEC.row1380,GridEC.row971,GridEC.row364,GridEC.row1510,GridEC.row3649,GridEC.row2062,GridEC.row3148,GridEC.row2180], by decide +kernel⟩

end TailCertificate.ECFamilies
