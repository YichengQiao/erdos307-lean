import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3569
import Erdos307.TailAudit.GridEC.R0749
import Erdos307.TailAudit.GridEC.R2935
import Erdos307.TailAudit.GridEC.R0071
import Erdos307.TailAudit.GridEC.R2972
import Erdos307.TailAudit.GridEC.R1771
import Erdos307.TailAudit.GridEC.R3400
import Erdos307.TailAudit.GridEC.R1789
import Erdos307.TailAudit.GridEC.R2228
import Erdos307.TailAudit.GridEC.R0384
import Erdos307.TailAudit.GridEC.R3388
import Erdos307.TailAudit.GridEC.R0851
import Erdos307.TailAudit.GridEC.R3058
import Erdos307.TailAudit.GridEC.R2574
import Erdos307.TailAudit.GridEC.R1392
import Erdos307.TailAudit.GridEC.R0477

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g072 : Group := ⟨[GridEC.row3569,GridEC.row749,GridEC.row2935,GridEC.row71,GridEC.row2972,GridEC.row1771,GridEC.row3400,GridEC.row1789,GridEC.row2228,GridEC.row384,GridEC.row3388,GridEC.row851,GridEC.row3058,GridEC.row2574,GridEC.row1392,GridEC.row477], by decide +kernel⟩

end TailCertificate.ECFamilies
