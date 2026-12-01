import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3602
import Erdos307.TailAudit.GridEC.R1193
import Erdos307.TailAudit.GridEC.R0890
import Erdos307.TailAudit.GridEC.R3228
import Erdos307.TailAudit.GridEC.R3146
import Erdos307.TailAudit.GridEC.R0021
import Erdos307.TailAudit.GridEC.R1458
import Erdos307.TailAudit.GridEC.R0216
import Erdos307.TailAudit.GridEC.R1329
import Erdos307.TailAudit.GridEC.R1167
import Erdos307.TailAudit.GridEC.R0922
import Erdos307.TailAudit.GridEC.R2259
import Erdos307.TailAudit.GridEC.R3596
import Erdos307.TailAudit.GridEC.R1981
import Erdos307.TailAudit.GridEC.R0218
import Erdos307.TailAudit.GridEC.R1512

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g006 : Group := ⟨[GridEC.row3602,GridEC.row1193,GridEC.row890,GridEC.row3228,GridEC.row3146,GridEC.row21,GridEC.row1458,GridEC.row216,GridEC.row1329,GridEC.row1167,GridEC.row922,GridEC.row2259,GridEC.row3596,GridEC.row1981,GridEC.row218,GridEC.row1512], by decide +kernel⟩

end TailCertificate.ECFamilies
