import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1203
import Erdos307.TailAudit.GridEC.R3129
import Erdos307.TailAudit.GridEC.R3681
import Erdos307.TailAudit.GridEC.R2032
import Erdos307.TailAudit.GridEC.R2625
import Erdos307.TailAudit.GridEC.R2709
import Erdos307.TailAudit.GridEC.R0559
import Erdos307.TailAudit.GridEC.R1705
import Erdos307.TailAudit.GridEC.R0829
import Erdos307.TailAudit.GridEC.R1563
import Erdos307.TailAudit.GridEC.R1725
import Erdos307.TailAudit.GridEC.R0036
import Erdos307.TailAudit.GridEC.R2218
import Erdos307.TailAudit.GridEC.R1481
import Erdos307.TailAudit.GridEC.R1061
import Erdos307.TailAudit.GridEC.R1829

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g075 : Group := ⟨[GridEC.row1203,GridEC.row3129,GridEC.row3681,GridEC.row2032,GridEC.row2625,GridEC.row2709,GridEC.row559,GridEC.row1705,GridEC.row829,GridEC.row1563,GridEC.row1725,GridEC.row36,GridEC.row2218,GridEC.row1481,GridEC.row1061,GridEC.row1829], by decide +kernel⟩

end TailCertificate.ECFamilies
