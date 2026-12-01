import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3526
import Erdos307.TailAudit.GridEC.R3411
import Erdos307.TailAudit.GridEC.R2874
import Erdos307.TailAudit.GridEC.R2149
import Erdos307.TailAudit.GridEC.R1390
import Erdos307.TailAudit.GridEC.R3312
import Erdos307.TailAudit.GridEC.R2686
import Erdos307.TailAudit.GridEC.R1892
import Erdos307.TailAudit.GridEC.R0558
import Erdos307.TailAudit.GridEC.R0556
import Erdos307.TailAudit.GridEC.R0948
import Erdos307.TailAudit.GridEC.R2890
import Erdos307.TailAudit.GridEC.R1881
import Erdos307.TailAudit.GridEC.R3350
import Erdos307.TailAudit.GridEC.R0791
import Erdos307.TailAudit.GridEC.R2376

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g032 : Group := ⟨[GridEC.row3526,GridEC.row3411,GridEC.row2874,GridEC.row2149,GridEC.row1390,GridEC.row3312,GridEC.row2686,GridEC.row1892,GridEC.row558,GridEC.row556,GridEC.row948,GridEC.row2890,GridEC.row1881,GridEC.row3350,GridEC.row791,GridEC.row2376], by decide +kernel⟩

end TailCertificate.ECFamilies
