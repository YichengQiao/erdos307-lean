import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0677
import Erdos307.TailAudit.GridEC.R0405
import Erdos307.TailAudit.GridEC.R0887
import Erdos307.TailAudit.GridEC.R0805
import Erdos307.TailAudit.GridEC.R1453
import Erdos307.TailAudit.GridEC.R0091
import Erdos307.TailAudit.GridEC.R1868
import Erdos307.TailAudit.GridEC.R0533
import Erdos307.TailAudit.GridEC.R1048
import Erdos307.TailAudit.GridEC.R3241
import Erdos307.TailAudit.GridEC.R1996
import Erdos307.TailAudit.GridEC.R3654
import Erdos307.TailAudit.GridEC.R1095
import Erdos307.TailAudit.GridEC.R2333
import Erdos307.TailAudit.GridEC.R1159
import Erdos307.TailAudit.GridEC.R1443

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g017 : Group := ⟨[GridEC.row677,GridEC.row405,GridEC.row887,GridEC.row805,GridEC.row1453,GridEC.row91,GridEC.row1868,GridEC.row533,GridEC.row1048,GridEC.row3241,GridEC.row1996,GridEC.row3654,GridEC.row1095,GridEC.row2333,GridEC.row1159,GridEC.row1443], by decide +kernel⟩

end TailCertificate.ECFamilies
