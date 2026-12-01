import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0409
import Erdos307.TailAudit.GridEC.R2692
import Erdos307.TailAudit.GridEC.R0303
import Erdos307.TailAudit.GridEC.R2389
import Erdos307.TailAudit.GridEC.R1069
import Erdos307.TailAudit.GridEC.R2340
import Erdos307.TailAudit.GridEC.R1564
import Erdos307.TailAudit.GridEC.R2992
import Erdos307.TailAudit.GridEC.R3292
import Erdos307.TailAudit.GridEC.R0913
import Erdos307.TailAudit.GridEC.R1958
import Erdos307.TailAudit.GridEC.R2963
import Erdos307.TailAudit.GridEC.R1418
import Erdos307.TailAudit.GridEC.R1089
import Erdos307.TailAudit.GridEC.R0497
import Erdos307.TailAudit.GridEC.R0131

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g012 : Group := ⟨[GridEC.row409,GridEC.row2692,GridEC.row303,GridEC.row2389,GridEC.row1069,GridEC.row2340,GridEC.row1564,GridEC.row2992,GridEC.row3292,GridEC.row913,GridEC.row1958,GridEC.row2963,GridEC.row1418,GridEC.row1089,GridEC.row497,GridEC.row131], by decide +kernel⟩

end TailCertificate.ECFamilies
