import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1830
import Erdos307.TailAudit.GridEC.R0660
import Erdos307.TailAudit.GridEC.R2920
import Erdos307.TailAudit.GridEC.R1099
import Erdos307.TailAudit.GridEC.R2464
import Erdos307.TailAudit.GridEC.R1755
import Erdos307.TailAudit.GridEC.R1852
import Erdos307.TailAudit.GridEC.R0009
import Erdos307.TailAudit.GridEC.R1682
import Erdos307.TailAudit.GridEC.R0157
import Erdos307.TailAudit.GridEC.R3662
import Erdos307.TailAudit.GridEC.R1633
import Erdos307.TailAudit.GridEC.R2174
import Erdos307.TailAudit.GridEC.R2954
import Erdos307.TailAudit.GridEC.R3391
import Erdos307.TailAudit.GridEC.R2818

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g008 : Group := ⟨[GridEC.row1830,GridEC.row660,GridEC.row2920,GridEC.row1099,GridEC.row2464,GridEC.row1755,GridEC.row1852,GridEC.row9,GridEC.row1682,GridEC.row157,GridEC.row3662,GridEC.row1633,GridEC.row2174,GridEC.row2954,GridEC.row3391,GridEC.row2818], by decide +kernel⟩

end TailCertificate.ECFamilies
