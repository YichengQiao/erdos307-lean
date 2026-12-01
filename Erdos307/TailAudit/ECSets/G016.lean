import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0572
import Erdos307.TailAudit.GridEC.R2030
import Erdos307.TailAudit.GridEC.R2484
import Erdos307.TailAudit.GridEC.R0609
import Erdos307.TailAudit.GridEC.R2469
import Erdos307.TailAudit.GridEC.R2743
import Erdos307.TailAudit.GridEC.R3289
import Erdos307.TailAudit.GridEC.R0669
import Erdos307.TailAudit.GridEC.R0165
import Erdos307.TailAudit.GridEC.R3635
import Erdos307.TailAudit.GridEC.R1337
import Erdos307.TailAudit.GridEC.R0053
import Erdos307.TailAudit.GridEC.R2073
import Erdos307.TailAudit.GridEC.R1209
import Erdos307.TailAudit.GridEC.R0720
import Erdos307.TailAudit.GridEC.R2226

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g016 : Group := ⟨[GridEC.row572,GridEC.row2030,GridEC.row2484,GridEC.row609,GridEC.row2469,GridEC.row2743,GridEC.row3289,GridEC.row669,GridEC.row165,GridEC.row3635,GridEC.row1337,GridEC.row53,GridEC.row2073,GridEC.row1209,GridEC.row720,GridEC.row2226], by decide +kernel⟩

end TailCertificate.ECFamilies
