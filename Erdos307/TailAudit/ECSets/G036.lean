import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0602
import Erdos307.TailAudit.GridEC.R0279
import Erdos307.TailAudit.GridEC.R0338
import Erdos307.TailAudit.GridEC.R3590
import Erdos307.TailAudit.GridEC.R0531
import Erdos307.TailAudit.GridEC.R1384
import Erdos307.TailAudit.GridEC.R3612
import Erdos307.TailAudit.GridEC.R3237
import Erdos307.TailAudit.GridEC.R0269
import Erdos307.TailAudit.GridEC.R1409
import Erdos307.TailAudit.GridEC.R3038
import Erdos307.TailAudit.GridEC.R0265
import Erdos307.TailAudit.GridEC.R3306
import Erdos307.TailAudit.GridEC.R1821
import Erdos307.TailAudit.GridEC.R1960
import Erdos307.TailAudit.GridEC.R2337

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g036 : Group := ⟨[GridEC.row602,GridEC.row279,GridEC.row338,GridEC.row3590,GridEC.row531,GridEC.row1384,GridEC.row3612,GridEC.row3237,GridEC.row269,GridEC.row1409,GridEC.row3038,GridEC.row265,GridEC.row3306,GridEC.row1821,GridEC.row1960,GridEC.row2337], by decide +kernel⟩

end TailCertificate.ECFamilies
