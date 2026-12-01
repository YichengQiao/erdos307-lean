import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3066
import Erdos307.TailAudit.GridEC.R1194
import Erdos307.TailAudit.GridEC.R0674
import Erdos307.TailAudit.GridEC.R2274
import Erdos307.TailAudit.GridEC.R0792
import Erdos307.TailAudit.GridEC.R0723
import Erdos307.TailAudit.GridEC.R1243
import Erdos307.TailAudit.GridEC.R1359
import Erdos307.TailAudit.GridEC.R1378
import Erdos307.TailAudit.GridEC.R1738
import Erdos307.TailAudit.GridEC.R0150
import Erdos307.TailAudit.GridEC.R2288
import Erdos307.TailAudit.GridEC.R2983
import Erdos307.TailAudit.GridEC.R0262
import Erdos307.TailAudit.GridEC.R1944
import Erdos307.TailAudit.GridEC.R2037

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g052 : Group := ⟨[GridEC.row3066,GridEC.row1194,GridEC.row674,GridEC.row2274,GridEC.row792,GridEC.row723,GridEC.row1243,GridEC.row1359,GridEC.row1378,GridEC.row1738,GridEC.row150,GridEC.row2288,GridEC.row2983,GridEC.row262,GridEC.row1944,GridEC.row2037], by decide +kernel⟩

end TailCertificate.ECFamilies
