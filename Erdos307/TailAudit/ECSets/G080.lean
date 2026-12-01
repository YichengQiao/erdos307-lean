import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1873
import Erdos307.TailAudit.GridEC.R2277
import Erdos307.TailAudit.GridEC.R0230
import Erdos307.TailAudit.GridEC.R2313
import Erdos307.TailAudit.GridEC.R2937
import Erdos307.TailAudit.GridEC.R0567
import Erdos307.TailAudit.GridEC.R1018
import Erdos307.TailAudit.GridEC.R2668
import Erdos307.TailAudit.GridEC.R2598
import Erdos307.TailAudit.GridEC.R1262
import Erdos307.TailAudit.GridEC.R1645
import Erdos307.TailAudit.GridEC.R0575
import Erdos307.TailAudit.GridEC.R0003

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g080 : Group := ⟨[GridEC.row1873,GridEC.row2277,GridEC.row230,GridEC.row2313,GridEC.row2937,GridEC.row567,GridEC.row1018,GridEC.row2668,GridEC.row2598,GridEC.row1262,GridEC.row1645,GridEC.row575,GridEC.row3], by decide +kernel⟩

end TailCertificate.ECFamilies
