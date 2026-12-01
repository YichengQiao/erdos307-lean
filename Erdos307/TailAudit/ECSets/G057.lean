import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2147
import Erdos307.TailAudit.GridEC.R3522
import Erdos307.TailAudit.GridEC.R0440
import Erdos307.TailAudit.GridEC.R2157
import Erdos307.TailAudit.GridEC.R1925
import Erdos307.TailAudit.GridEC.R0089
import Erdos307.TailAudit.GridEC.R2857
import Erdos307.TailAudit.GridEC.R0745
import Erdos307.TailAudit.GridEC.R3045
import Erdos307.TailAudit.GridEC.R2950
import Erdos307.TailAudit.GridEC.R0096
import Erdos307.TailAudit.GridEC.R2522
import Erdos307.TailAudit.GridEC.R3139
import Erdos307.TailAudit.GridEC.R0469
import Erdos307.TailAudit.GridEC.R2680
import Erdos307.TailAudit.GridEC.R1001

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g057 : Group := ⟨[GridEC.row2147,GridEC.row3522,GridEC.row440,GridEC.row2157,GridEC.row1925,GridEC.row89,GridEC.row2857,GridEC.row745,GridEC.row3045,GridEC.row2950,GridEC.row96,GridEC.row2522,GridEC.row3139,GridEC.row469,GridEC.row2680,GridEC.row1001], by decide +kernel⟩

end TailCertificate.ECFamilies
