import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1998
import Erdos307.TailAudit.GridEC.R0555
import Erdos307.TailAudit.GridEC.R2520
import Erdos307.TailAudit.GridEC.R0563
import Erdos307.TailAudit.GridEC.R3621
import Erdos307.TailAudit.GridEC.R0356
import Erdos307.TailAudit.GridEC.R0100
import Erdos307.TailAudit.GridEC.R1259
import Erdos307.TailAudit.GridEC.R0200
import Erdos307.TailAudit.GridEC.R0597
import Erdos307.TailAudit.GridEC.R0766
import Erdos307.TailAudit.GridEC.R0838
import Erdos307.TailAudit.GridEC.R0019
import Erdos307.TailAudit.GridEC.R2879
import Erdos307.TailAudit.GridEC.R3470
import Erdos307.TailAudit.GridEC.R2988

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g004 : Group := ⟨[GridEC.row1998,GridEC.row555,GridEC.row2520,GridEC.row563,GridEC.row3621,GridEC.row356,GridEC.row100,GridEC.row1259,GridEC.row200,GridEC.row597,GridEC.row766,GridEC.row838,GridEC.row19,GridEC.row2879,GridEC.row3470,GridEC.row2988], by decide +kernel⟩

end TailCertificate.ECFamilies
