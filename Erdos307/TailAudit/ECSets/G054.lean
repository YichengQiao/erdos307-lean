import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1064
import Erdos307.TailAudit.GridEC.R1437
import Erdos307.TailAudit.GridEC.R0398
import Erdos307.TailAudit.GridEC.R0059
import Erdos307.TailAudit.GridEC.R2924
import Erdos307.TailAudit.GridEC.R2673
import Erdos307.TailAudit.GridEC.R1304
import Erdos307.TailAudit.GridEC.R3120
import Erdos307.TailAudit.GridEC.R2321
import Erdos307.TailAudit.GridEC.R0546
import Erdos307.TailAudit.GridEC.R1884
import Erdos307.TailAudit.GridEC.R0478
import Erdos307.TailAudit.GridEC.R0122
import Erdos307.TailAudit.GridEC.R0820
import Erdos307.TailAudit.GridEC.R1957
import Erdos307.TailAudit.GridEC.R2160

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g054 : Group := ⟨[GridEC.row1064,GridEC.row1437,GridEC.row398,GridEC.row59,GridEC.row2924,GridEC.row2673,GridEC.row1304,GridEC.row3120,GridEC.row2321,GridEC.row546,GridEC.row1884,GridEC.row478,GridEC.row122,GridEC.row820,GridEC.row1957,GridEC.row2160], by decide +kernel⟩

end TailCertificate.ECFamilies
