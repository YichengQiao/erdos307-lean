import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3407
import Erdos307.TailAudit.GridEC.R2763
import Erdos307.TailAudit.GridEC.R3027
import Erdos307.TailAudit.GridEC.R1245
import Erdos307.TailAudit.GridEC.R1505
import Erdos307.TailAudit.GridEC.R2864
import Erdos307.TailAudit.GridEC.R3173
import Erdos307.TailAudit.GridEC.R2964
import Erdos307.TailAudit.GridEC.R2265
import Erdos307.TailAudit.GridEC.R2563
import Erdos307.TailAudit.GridEC.R1414
import Erdos307.TailAudit.GridEC.R0459
import Erdos307.TailAudit.GridEC.R3202
import Erdos307.TailAudit.GridEC.R2662
import Erdos307.TailAudit.GridEC.R1047
import Erdos307.TailAudit.GridEC.R3158

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g059 : Group := ⟨[GridEC.row3407,GridEC.row2763,GridEC.row3027,GridEC.row1245,GridEC.row1505,GridEC.row2864,GridEC.row3173,GridEC.row2964,GridEC.row2265,GridEC.row2563,GridEC.row1414,GridEC.row459,GridEC.row3202,GridEC.row2662,GridEC.row1047,GridEC.row3158], by decide +kernel⟩

end TailCertificate.ECFamilies
