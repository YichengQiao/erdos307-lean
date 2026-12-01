import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3574
import Erdos307.TailAudit.GridEC.R3682
import Erdos307.TailAudit.GridEC.R0242
import Erdos307.TailAudit.GridEC.R0645
import Erdos307.TailAudit.GridEC.R1462
import Erdos307.TailAudit.GridEC.R3595
import Erdos307.TailAudit.GridEC.R2006
import Erdos307.TailAudit.GridEC.R3063
import Erdos307.TailAudit.GridEC.R2411
import Erdos307.TailAudit.GridEC.R1932
import Erdos307.TailAudit.GridEC.R1612
import Erdos307.TailAudit.GridEC.R0233
import Erdos307.TailAudit.GridEC.R1045
import Erdos307.TailAudit.GridEC.R3048
import Erdos307.TailAudit.GridEC.R1007
import Erdos307.TailAudit.GridEC.R2104

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g058 : Group := ⟨[GridEC.row3574,GridEC.row3682,GridEC.row242,GridEC.row645,GridEC.row1462,GridEC.row3595,GridEC.row2006,GridEC.row3063,GridEC.row2411,GridEC.row1932,GridEC.row1612,GridEC.row233,GridEC.row1045,GridEC.row3048,GridEC.row1007,GridEC.row2104], by decide +kernel⟩

end TailCertificate.ECFamilies
