import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2766
import Erdos307.TailAudit.GridEC.R3136
import Erdos307.TailAudit.GridEC.R1632
import Erdos307.TailAudit.GridEC.R1604
import Erdos307.TailAudit.GridEC.R3276
import Erdos307.TailAudit.GridEC.R3187
import Erdos307.TailAudit.GridEC.R0684
import Erdos307.TailAudit.GridEC.R1126
import Erdos307.TailAudit.GridEC.R2517
import Erdos307.TailAudit.GridEC.R0868
import Erdos307.TailAudit.GridEC.R1847
import Erdos307.TailAudit.GridEC.R3572
import Erdos307.TailAudit.GridEC.R0955
import Erdos307.TailAudit.GridEC.R1965
import Erdos307.TailAudit.GridEC.R0314
import Erdos307.TailAudit.GridEC.R0456

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g035 : Group := ⟨[GridEC.row2766,GridEC.row3136,GridEC.row1632,GridEC.row1604,GridEC.row3276,GridEC.row3187,GridEC.row684,GridEC.row1126,GridEC.row2517,GridEC.row868,GridEC.row1847,GridEC.row3572,GridEC.row955,GridEC.row1965,GridEC.row314,GridEC.row456], by decide +kernel⟩

end TailCertificate.ECFamilies
