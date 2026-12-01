import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1529
import Erdos307.TailAudit.GridEC.R3218
import Erdos307.TailAudit.GridEC.R1265
import Erdos307.TailAudit.GridEC.R2899
import Erdos307.TailAudit.GridEC.R1149
import Erdos307.TailAudit.GridEC.R3138
import Erdos307.TailAudit.GridEC.R3019
import Erdos307.TailAudit.GridEC.R3476
import Erdos307.TailAudit.GridEC.R0191
import Erdos307.TailAudit.GridEC.R0737
import Erdos307.TailAudit.GridEC.R0564
import Erdos307.TailAudit.GridEC.R1053
import Erdos307.TailAudit.GridEC.R0347
import Erdos307.TailAudit.GridEC.R0505
import Erdos307.TailAudit.GridEC.R0722
import Erdos307.TailAudit.GridEC.R0652

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g039 : Group := ⟨[GridEC.row1529,GridEC.row3218,GridEC.row1265,GridEC.row2899,GridEC.row1149,GridEC.row3138,GridEC.row3019,GridEC.row3476,GridEC.row191,GridEC.row737,GridEC.row564,GridEC.row1053,GridEC.row347,GridEC.row505,GridEC.row722,GridEC.row652], by decide +kernel⟩

end TailCertificate.ECFamilies
