import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0970
import Erdos307.TailAudit.GridEC.R1497
import Erdos307.TailAudit.GridEC.R1760
import Erdos307.TailAudit.GridEC.R0590
import Erdos307.TailAudit.GridEC.R2955
import Erdos307.TailAudit.GridEC.R0814
import Erdos307.TailAudit.GridEC.R3262
import Erdos307.TailAudit.GridEC.R2630
import Erdos307.TailAudit.GridEC.R0181
import Erdos307.TailAudit.GridEC.R1626
import Erdos307.TailAudit.GridEC.R0223
import Erdos307.TailAudit.GridEC.R1782
import Erdos307.TailAudit.GridEC.R1485
import Erdos307.TailAudit.GridEC.R3642
import Erdos307.TailAudit.GridEC.R0525
import Erdos307.TailAudit.GridEC.R1137

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g069 : Group := ⟨[GridEC.row970,GridEC.row1497,GridEC.row1760,GridEC.row590,GridEC.row2955,GridEC.row814,GridEC.row3262,GridEC.row2630,GridEC.row181,GridEC.row1626,GridEC.row223,GridEC.row1782,GridEC.row1485,GridEC.row3642,GridEC.row525,GridEC.row1137], by decide +kernel⟩

end TailCertificate.ECFamilies
