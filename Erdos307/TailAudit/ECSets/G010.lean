import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0060
import Erdos307.TailAudit.GridEC.R3348
import Erdos307.TailAudit.GridEC.R1079
import Erdos307.TailAudit.GridEC.R1331
import Erdos307.TailAudit.GridEC.R1808
import Erdos307.TailAudit.GridEC.R3288
import Erdos307.TailAudit.GridEC.R0769
import Erdos307.TailAudit.GridEC.R3383
import Erdos307.TailAudit.GridEC.R1629
import Erdos307.TailAudit.GridEC.R0429
import Erdos307.TailAudit.GridEC.R1074
import Erdos307.TailAudit.GridEC.R1351
import Erdos307.TailAudit.GridEC.R0825
import Erdos307.TailAudit.GridEC.R0541
import Erdos307.TailAudit.GridEC.R2107
import Erdos307.TailAudit.GridEC.R1674

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g010 : Group := ⟨[GridEC.row60,GridEC.row3348,GridEC.row1079,GridEC.row1331,GridEC.row1808,GridEC.row3288,GridEC.row769,GridEC.row3383,GridEC.row1629,GridEC.row429,GridEC.row1074,GridEC.row1351,GridEC.row825,GridEC.row541,GridEC.row2107,GridEC.row1674], by decide +kernel⟩

end TailCertificate.ECFamilies
