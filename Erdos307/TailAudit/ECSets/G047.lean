import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1889
import Erdos307.TailAudit.GridEC.R0752
import Erdos307.TailAudit.GridEC.R1333
import Erdos307.TailAudit.GridEC.R2733
import Erdos307.TailAudit.GridEC.R3464
import Erdos307.TailAudit.GridEC.R2257
import Erdos307.TailAudit.GridEC.R1885
import Erdos307.TailAudit.GridEC.R2143
import Erdos307.TailAudit.GridEC.R1258
import Erdos307.TailAudit.GridEC.R0258
import Erdos307.TailAudit.GridEC.R1618
import Erdos307.TailAudit.GridEC.R3116
import Erdos307.TailAudit.GridEC.R0494
import Erdos307.TailAudit.GridEC.R0717
import Erdos307.TailAudit.GridEC.R0116
import Erdos307.TailAudit.GridEC.R1590

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g047 : Group := ⟨[GridEC.row1889,GridEC.row752,GridEC.row1333,GridEC.row2733,GridEC.row3464,GridEC.row2257,GridEC.row1885,GridEC.row2143,GridEC.row1258,GridEC.row258,GridEC.row1618,GridEC.row3116,GridEC.row494,GridEC.row717,GridEC.row116,GridEC.row1590], by decide +kernel⟩

end TailCertificate.ECFamilies
