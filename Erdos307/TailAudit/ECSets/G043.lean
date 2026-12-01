import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1861
import Erdos307.TailAudit.GridEC.R2193
import Erdos307.TailAudit.GridEC.R1667
import Erdos307.TailAudit.GridEC.R1592
import Erdos307.TailAudit.GridEC.R0363
import Erdos307.TailAudit.GridEC.R0721
import Erdos307.TailAudit.GridEC.R3025
import Erdos307.TailAudit.GridEC.R1027
import Erdos307.TailAudit.GridEC.R1494
import Erdos307.TailAudit.GridEC.R2901
import Erdos307.TailAudit.GridEC.R3088
import Erdos307.TailAudit.GridEC.R1005
import Erdos307.TailAudit.GridEC.R2825
import Erdos307.TailAudit.GridEC.R1511
import Erdos307.TailAudit.GridEC.R2485
import Erdos307.TailAudit.GridEC.R2742

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g043 : Group := ⟨[GridEC.row1861,GridEC.row2193,GridEC.row1667,GridEC.row1592,GridEC.row363,GridEC.row721,GridEC.row3025,GridEC.row1027,GridEC.row1494,GridEC.row2901,GridEC.row3088,GridEC.row1005,GridEC.row2825,GridEC.row1511,GridEC.row2485,GridEC.row2742], by decide +kernel⟩

end TailCertificate.ECFamilies
