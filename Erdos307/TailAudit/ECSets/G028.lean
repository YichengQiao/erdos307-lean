import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0256
import Erdos307.TailAudit.GridEC.R3039
import Erdos307.TailAudit.GridEC.R0918
import Erdos307.TailAudit.GridEC.R1127
import Erdos307.TailAudit.GridEC.R1287
import Erdos307.TailAudit.GridEC.R0920
import Erdos307.TailAudit.GridEC.R0151
import Erdos307.TailAudit.GridEC.R1923
import Erdos307.TailAudit.GridEC.R1961
import Erdos307.TailAudit.GridEC.R2105
import Erdos307.TailAudit.GridEC.R1173
import Erdos307.TailAudit.GridEC.R2453
import Erdos307.TailAudit.GridEC.R3111
import Erdos307.TailAudit.GridEC.R0289
import Erdos307.TailAudit.GridEC.R0167
import Erdos307.TailAudit.GridEC.R0011

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g028 : Group := ⟨[GridEC.row256,GridEC.row3039,GridEC.row918,GridEC.row1127,GridEC.row1287,GridEC.row920,GridEC.row151,GridEC.row1923,GridEC.row1961,GridEC.row2105,GridEC.row1173,GridEC.row2453,GridEC.row3111,GridEC.row289,GridEC.row167,GridEC.row11], by decide +kernel⟩

end TailCertificate.ECFamilies
