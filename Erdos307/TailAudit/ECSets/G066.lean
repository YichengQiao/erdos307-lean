import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2103
import Erdos307.TailAudit.GridEC.R2811
import Erdos307.TailAudit.GridEC.R1666
import Erdos307.TailAudit.GridEC.R1711
import Erdos307.TailAudit.GridEC.R1524
import Erdos307.TailAudit.GridEC.R3316
import Erdos307.TailAudit.GridEC.R1531
import Erdos307.TailAudit.GridEC.R2711
import Erdos307.TailAudit.GridEC.R2430
import Erdos307.TailAudit.GridEC.R0796
import Erdos307.TailAudit.GridEC.R0215
import Erdos307.TailAudit.GridEC.R2553
import Erdos307.TailAudit.GridEC.R1597
import Erdos307.TailAudit.GridEC.R2455
import Erdos307.TailAudit.GridEC.R0596
import Erdos307.TailAudit.GridEC.R0656

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g066 : Group := ⟨[GridEC.row2103,GridEC.row2811,GridEC.row1666,GridEC.row1711,GridEC.row1524,GridEC.row3316,GridEC.row1531,GridEC.row2711,GridEC.row2430,GridEC.row796,GridEC.row215,GridEC.row2553,GridEC.row1597,GridEC.row2455,GridEC.row596,GridEC.row656], by decide +kernel⟩

end TailCertificate.ECFamilies
