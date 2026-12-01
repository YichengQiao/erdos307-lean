import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0149
import Erdos307.TailAudit.GridEC.R0681
import Erdos307.TailAudit.GridEC.R1670
import Erdos307.TailAudit.GridEC.R0337
import Erdos307.TailAudit.GridEC.R1076
import Erdos307.TailAudit.GridEC.R3353
import Erdos307.TailAudit.GridEC.R0707
import Erdos307.TailAudit.GridEC.R1931
import Erdos307.TailAudit.GridEC.R1790
import Erdos307.TailAudit.GridEC.R2689
import Erdos307.TailAudit.GridEC.R2194
import Erdos307.TailAudit.GridEC.R3051
import Erdos307.TailAudit.GridEC.R0858
import Erdos307.TailAudit.GridEC.R0638
import Erdos307.TailAudit.GridEC.R2891
import Erdos307.TailAudit.GridEC.R2385

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g038 : Group := ⟨[GridEC.row149,GridEC.row681,GridEC.row1670,GridEC.row337,GridEC.row1076,GridEC.row3353,GridEC.row707,GridEC.row1931,GridEC.row1790,GridEC.row2689,GridEC.row2194,GridEC.row3051,GridEC.row858,GridEC.row638,GridEC.row2891,GridEC.row2385], by decide +kernel⟩

end TailCertificate.ECFamilies
