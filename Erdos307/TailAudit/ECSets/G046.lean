import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2741
import Erdos307.TailAudit.GridEC.R1502
import Erdos307.TailAudit.GridEC.R0727
import Erdos307.TailAudit.GridEC.R0202
import Erdos307.TailAudit.GridEC.R1223
import Erdos307.TailAudit.GridEC.R0718
import Erdos307.TailAudit.GridEC.R1356
import Erdos307.TailAudit.GridEC.R1828
import Erdos307.TailAudit.GridEC.R0134
import Erdos307.TailAudit.GridEC.R1479
import Erdos307.TailAudit.GridEC.R2566
import Erdos307.TailAudit.GridEC.R0343
import Erdos307.TailAudit.GridEC.R2953
import Erdos307.TailAudit.GridEC.R1360
import Erdos307.TailAudit.GridEC.R2476
import Erdos307.TailAudit.GridEC.R0295

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g046 : Group := ⟨[GridEC.row2741,GridEC.row1502,GridEC.row727,GridEC.row202,GridEC.row1223,GridEC.row718,GridEC.row1356,GridEC.row1828,GridEC.row134,GridEC.row1479,GridEC.row2566,GridEC.row343,GridEC.row2953,GridEC.row1360,GridEC.row2476,GridEC.row295], by decide +kernel⟩

end TailCertificate.ECFamilies
