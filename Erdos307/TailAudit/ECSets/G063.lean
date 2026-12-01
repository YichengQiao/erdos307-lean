import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3361
import Erdos307.TailAudit.GridEC.R0522
import Erdos307.TailAudit.GridEC.R0595
import Erdos307.TailAudit.GridEC.R0888
import Erdos307.TailAudit.GridEC.R2247
import Erdos307.TailAudit.GridEC.R0790
import Erdos307.TailAudit.GridEC.R1463
import Erdos307.TailAudit.GridEC.R2040
import Erdos307.TailAudit.GridEC.R2612
import Erdos307.TailAudit.GridEC.R2515
import Erdos307.TailAudit.GridEC.R2014
import Erdos307.TailAudit.GridEC.R2827
import Erdos307.TailAudit.GridEC.R2657
import Erdos307.TailAudit.GridEC.R3665
import Erdos307.TailAudit.GridEC.R1762
import Erdos307.TailAudit.GridEC.R3524

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g063 : Group := ⟨[GridEC.row3361,GridEC.row522,GridEC.row595,GridEC.row888,GridEC.row2247,GridEC.row790,GridEC.row1463,GridEC.row2040,GridEC.row2612,GridEC.row2515,GridEC.row2014,GridEC.row2827,GridEC.row2657,GridEC.row3665,GridEC.row1762,GridEC.row3524], by decide +kernel⟩

end TailCertificate.ECFamilies
