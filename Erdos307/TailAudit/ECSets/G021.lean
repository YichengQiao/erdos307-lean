import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1716
import Erdos307.TailAudit.GridEC.R3070
import Erdos307.TailAudit.GridEC.R2202
import Erdos307.TailAudit.GridEC.R3503
import Erdos307.TailAudit.GridEC.R1904
import Erdos307.TailAudit.GridEC.R2011
import Erdos307.TailAudit.GridEC.R3043
import Erdos307.TailAudit.GridEC.R3152
import Erdos307.TailAudit.GridEC.R0062
import Erdos307.TailAudit.GridEC.R3057
import Erdos307.TailAudit.GridEC.R1269
import Erdos307.TailAudit.GridEC.R2502
import Erdos307.TailAudit.GridEC.R2196
import Erdos307.TailAudit.GridEC.R1972
import Erdos307.TailAudit.GridEC.R1866
import Erdos307.TailAudit.GridEC.R0298

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g021 : Group := ⟨[GridEC.row1716,GridEC.row3070,GridEC.row2202,GridEC.row3503,GridEC.row1904,GridEC.row2011,GridEC.row3043,GridEC.row3152,GridEC.row62,GridEC.row3057,GridEC.row1269,GridEC.row2502,GridEC.row2196,GridEC.row1972,GridEC.row1866,GridEC.row298], by decide +kernel⟩

end TailCertificate.ECFamilies
