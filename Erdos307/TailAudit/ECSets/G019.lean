import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3142
import Erdos307.TailAudit.GridEC.R0136
import Erdos307.TailAudit.GridEC.R0637
import Erdos307.TailAudit.GridEC.R0741
import Erdos307.TailAudit.GridEC.R3622
import Erdos307.TailAudit.GridEC.R1812
import Erdos307.TailAudit.GridEC.R1775
import Erdos307.TailAudit.GridEC.R2575
import Erdos307.TailAudit.GridEC.R3601
import Erdos307.TailAudit.GridEC.R2634
import Erdos307.TailAudit.GridEC.R1410
import Erdos307.TailAudit.GridEC.R2897
import Erdos307.TailAudit.GridEC.R2549
import Erdos307.TailAudit.GridEC.R2807
import Erdos307.TailAudit.GridEC.R0626
import Erdos307.TailAudit.GridEC.R2355

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g019 : Group := ⟨[GridEC.row3142,GridEC.row136,GridEC.row637,GridEC.row741,GridEC.row3622,GridEC.row1812,GridEC.row1775,GridEC.row2575,GridEC.row3601,GridEC.row2634,GridEC.row1410,GridEC.row2897,GridEC.row2549,GridEC.row2807,GridEC.row626,GridEC.row2355], by decide +kernel⟩

end TailCertificate.ECFamilies
