import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0938
import Erdos307.TailAudit.GridEC.R1692
import Erdos307.TailAudit.GridEC.R3679
import Erdos307.TailAudit.GridEC.R1909
import Erdos307.TailAudit.GridEC.R2100
import Erdos307.TailAudit.GridEC.R3269
import Erdos307.TailAudit.GridEC.R2840
import Erdos307.TailAudit.GridEC.R1129
import Erdos307.TailAudit.GridEC.R3446
import Erdos307.TailAudit.GridEC.R0515
import Erdos307.TailAudit.GridEC.R1858
import Erdos307.TailAudit.GridEC.R0653
import Erdos307.TailAudit.GridEC.R3444
import Erdos307.TailAudit.GridEC.R0192
import Erdos307.TailAudit.GridEC.R3559
import Erdos307.TailAudit.GridEC.R0702

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g033 : Group := ⟨[GridEC.row938,GridEC.row1692,GridEC.row3679,GridEC.row1909,GridEC.row2100,GridEC.row3269,GridEC.row2840,GridEC.row1129,GridEC.row3446,GridEC.row515,GridEC.row1858,GridEC.row653,GridEC.row3444,GridEC.row192,GridEC.row3559,GridEC.row702], by decide +kernel⟩

end TailCertificate.ECFamilies
