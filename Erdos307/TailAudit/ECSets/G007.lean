import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1228
import Erdos307.TailAudit.GridEC.R3389
import Erdos307.TailAudit.GridEC.R2345
import Erdos307.TailAudit.GridEC.R2976
import Erdos307.TailAudit.GridEC.R3267
import Erdos307.TailAudit.GridEC.R3214
import Erdos307.TailAudit.GridEC.R3406
import Erdos307.TailAudit.GridEC.R1474
import Erdos307.TailAudit.GridEC.R2932
import Erdos307.TailAudit.GridEC.R0886
import Erdos307.TailAudit.GridEC.R3141
import Erdos307.TailAudit.GridEC.R1097
import Erdos307.TailAudit.GridEC.R3268
import Erdos307.TailAudit.GridEC.R3179
import Erdos307.TailAudit.GridEC.R0147
import Erdos307.TailAudit.GridEC.R0331

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g007 : Group := ⟨[GridEC.row1228,GridEC.row3389,GridEC.row2345,GridEC.row2976,GridEC.row3267,GridEC.row3214,GridEC.row3406,GridEC.row1474,GridEC.row2932,GridEC.row886,GridEC.row3141,GridEC.row1097,GridEC.row3268,GridEC.row3179,GridEC.row147,GridEC.row331], by decide +kernel⟩

end TailCertificate.ECFamilies
