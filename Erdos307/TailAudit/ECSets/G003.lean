import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1406
import Erdos307.TailAudit.GridEC.R2945
import Erdos307.TailAudit.GridEC.R3226
import Erdos307.TailAudit.GridEC.R0105
import Erdos307.TailAudit.GridEC.R2033
import Erdos307.TailAudit.GridEC.R0882
import Erdos307.TailAudit.GridEC.R1557
import Erdos307.TailAudit.GridEC.R0342
import Erdos307.TailAudit.GridEC.R1241
import Erdos307.TailAudit.GridEC.R1763
import Erdos307.TailAudit.GridEC.R2710
import Erdos307.TailAudit.GridEC.R2981
import Erdos307.TailAudit.GridEC.R0932
import Erdos307.TailAudit.GridEC.R1515
import Erdos307.TailAudit.GridEC.R0663
import Erdos307.TailAudit.GridEC.R1394

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g003 : Group := ⟨[GridEC.row1406,GridEC.row2945,GridEC.row3226,GridEC.row105,GridEC.row2033,GridEC.row882,GridEC.row1557,GridEC.row342,GridEC.row1241,GridEC.row1763,GridEC.row2710,GridEC.row2981,GridEC.row932,GridEC.row1515,GridEC.row663,GridEC.row1394], by decide +kernel⟩

end TailCertificate.ECFamilies
