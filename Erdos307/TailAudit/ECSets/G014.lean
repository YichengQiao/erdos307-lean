import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0757
import Erdos307.TailAudit.GridEC.R0117
import Erdos307.TailAudit.GridEC.R1349
import Erdos307.TailAudit.GridEC.R3109
import Erdos307.TailAudit.GridEC.R2978
import Erdos307.TailAudit.GridEC.R3531
import Erdos307.TailAudit.GridEC.R1229
import Erdos307.TailAudit.GridEC.R0412
import Erdos307.TailAudit.GridEC.R2843
import Erdos307.TailAudit.GridEC.R2431
import Erdos307.TailAudit.GridEC.R1207
import Erdos307.TailAudit.GridEC.R2415
import Erdos307.TailAudit.GridEC.R3513
import Erdos307.TailAudit.GridEC.R0981
import Erdos307.TailAudit.GridEC.R3550
import Erdos307.TailAudit.GridEC.R1580

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g014 : Group := ⟨[GridEC.row757,GridEC.row117,GridEC.row1349,GridEC.row3109,GridEC.row2978,GridEC.row3531,GridEC.row1229,GridEC.row412,GridEC.row2843,GridEC.row2431,GridEC.row1207,GridEC.row2415,GridEC.row3513,GridEC.row981,GridEC.row3550,GridEC.row1580], by decide +kernel⟩

end TailCertificate.ECFamilies
