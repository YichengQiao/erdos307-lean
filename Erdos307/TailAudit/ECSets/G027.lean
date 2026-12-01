import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1946
import Erdos307.TailAudit.GridEC.R2309
import Erdos307.TailAudit.GridEC.R0809
import Erdos307.TailAudit.GridEC.R2154
import Erdos307.TailAudit.GridEC.R2620
import Erdos307.TailAudit.GridEC.R0709
import Erdos307.TailAudit.GridEC.R1293
import Erdos307.TailAudit.GridEC.R1301
import Erdos307.TailAudit.GridEC.R3685
import Erdos307.TailAudit.GridEC.R2298
import Erdos307.TailAudit.GridEC.R2556
import Erdos307.TailAudit.GridEC.R2851
import Erdos307.TailAudit.GridEC.R0130
import Erdos307.TailAudit.GridEC.R0565
import Erdos307.TailAudit.GridEC.R3669
import Erdos307.TailAudit.GridEC.R1744

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g027 : Group := ⟨[GridEC.row1946,GridEC.row2309,GridEC.row809,GridEC.row2154,GridEC.row2620,GridEC.row709,GridEC.row1293,GridEC.row1301,GridEC.row3685,GridEC.row2298,GridEC.row2556,GridEC.row2851,GridEC.row130,GridEC.row565,GridEC.row3669,GridEC.row1744], by decide +kernel⟩

end TailCertificate.ECFamilies
