import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2477
import Erdos307.TailAudit.GridEC.R0427
import Erdos307.TailAudit.GridEC.R1367
import Erdos307.TailAudit.GridEC.R2086
import Erdos307.TailAudit.GridEC.R0943
import Erdos307.TailAudit.GridEC.R2183
import Erdos307.TailAudit.GridEC.R0933
import Erdos307.TailAudit.GridEC.R3155
import Erdos307.TailAudit.GridEC.R3440
import Erdos307.TailAudit.GridEC.R1662
import Erdos307.TailAudit.GridEC.R1779
import Erdos307.TailAudit.GridEC.R1230
import Erdos307.TailAudit.GridEC.R3243
import Erdos307.TailAudit.GridEC.R2312
import Erdos307.TailAudit.GridEC.R2384
import Erdos307.TailAudit.GridEC.R0253

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g051 : Group := ⟨[GridEC.row2477,GridEC.row427,GridEC.row1367,GridEC.row2086,GridEC.row943,GridEC.row2183,GridEC.row933,GridEC.row3155,GridEC.row3440,GridEC.row1662,GridEC.row1779,GridEC.row1230,GridEC.row3243,GridEC.row2312,GridEC.row2384,GridEC.row253], by decide +kernel⟩

end TailCertificate.ECFamilies
