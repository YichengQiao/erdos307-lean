import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0234
import Erdos307.TailAudit.GridEC.R2754
import Erdos307.TailAudit.GridEC.R2760
import Erdos307.TailAudit.GridEC.R0462
import Erdos307.TailAudit.GridEC.R1514
import Erdos307.TailAudit.GridEC.R0077
import Erdos307.TailAudit.GridEC.R2087
import Erdos307.TailAudit.GridEC.R0881
import Erdos307.TailAudit.GridEC.R0542
import Erdos307.TailAudit.GridEC.R0964
import Erdos307.TailAudit.GridEC.R1040
import Erdos307.TailAudit.GridEC.R1434
import Erdos307.TailAudit.GridEC.R2408
import Erdos307.TailAudit.GridEC.R2005
import Erdos307.TailAudit.GridEC.R2677
import Erdos307.TailAudit.GridEC.R2001

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g020 : Group := ⟨[GridEC.row234,GridEC.row2754,GridEC.row2760,GridEC.row462,GridEC.row1514,GridEC.row77,GridEC.row2087,GridEC.row881,GridEC.row542,GridEC.row964,GridEC.row1040,GridEC.row1434,GridEC.row2408,GridEC.row2005,GridEC.row2677,GridEC.row2001], by decide +kernel⟩

end TailCertificate.ECFamilies
