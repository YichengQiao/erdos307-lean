import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0880
import Erdos307.TailAudit.GridEC.R2188
import Erdos307.TailAudit.GridEC.R2980
import Erdos307.TailAudit.GridEC.R1078
import Erdos307.TailAudit.GridEC.R1994
import Erdos307.TailAudit.GridEC.R2588
import Erdos307.TailAudit.GridEC.R1707
import Erdos307.TailAudit.GridEC.R3516
import Erdos307.TailAudit.GridEC.R3623
import Erdos307.TailAudit.GridEC.R1098
import Erdos307.TailAudit.GridEC.R1369
import Erdos307.TailAudit.GridEC.R0143
import Erdos307.TailAudit.GridEC.R2593
import Erdos307.TailAudit.GridEC.R0437
import Erdos307.TailAudit.GridEC.R2217
import Erdos307.TailAudit.GridEC.R0582

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g029 : Group := ⟨[GridEC.row880,GridEC.row2188,GridEC.row2980,GridEC.row1078,GridEC.row1994,GridEC.row2588,GridEC.row1707,GridEC.row3516,GridEC.row3623,GridEC.row1098,GridEC.row1369,GridEC.row143,GridEC.row2593,GridEC.row437,GridEC.row2217,GridEC.row582], by decide +kernel⟩

end TailCertificate.ECFamilies
