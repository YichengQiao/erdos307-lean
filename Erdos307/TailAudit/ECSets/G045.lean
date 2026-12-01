import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1551
import Erdos307.TailAudit.GridEC.R2481
import Erdos307.TailAudit.GridEC.R0473
import Erdos307.TailAudit.GridEC.R0906
import Erdos307.TailAudit.GridEC.R1520
import Erdos307.TailAudit.GridEC.R0777
import Erdos307.TailAudit.GridEC.R2491
import Erdos307.TailAudit.GridEC.R1545
import Erdos307.TailAudit.GridEC.R1742
import Erdos307.TailAudit.GridEC.R1964
import Erdos307.TailAudit.GridEC.R2074
import Erdos307.TailAudit.GridEC.R3689
import Erdos307.TailAudit.GridEC.R1951
import Erdos307.TailAudit.GridEC.R2968
import Erdos307.TailAudit.GridEC.R3541
import Erdos307.TailAudit.GridEC.R0257

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g045 : Group := ⟨[GridEC.row1551,GridEC.row2481,GridEC.row473,GridEC.row906,GridEC.row1520,GridEC.row777,GridEC.row2491,GridEC.row1545,GridEC.row1742,GridEC.row1964,GridEC.row2074,GridEC.row3689,GridEC.row1951,GridEC.row2968,GridEC.row3541,GridEC.row257], by decide +kernel⟩

end TailCertificate.ECFamilies
