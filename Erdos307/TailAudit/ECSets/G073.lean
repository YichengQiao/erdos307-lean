import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1238
import Erdos307.TailAudit.GridEC.R3233
import Erdos307.TailAudit.GridEC.R1288
import Erdos307.TailAudit.GridEC.R0798
import Erdos307.TailAudit.GridEC.R1085
import Erdos307.TailAudit.GridEC.R3166
import Erdos307.TailAudit.GridEC.R1803
import Erdos307.TailAudit.GridEC.R1000
import Erdos307.TailAudit.GridEC.R2719
import Erdos307.TailAudit.GridEC.R0285
import Erdos307.TailAudit.GridEC.R1784
import Erdos307.TailAudit.GridEC.R2112
import Erdos307.TailAudit.GridEC.R1247
import Erdos307.TailAudit.GridEC.R2791
import Erdos307.TailAudit.GridEC.R1267
import Erdos307.TailAudit.GridEC.R1883

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g073 : Group := ⟨[GridEC.row1238,GridEC.row3233,GridEC.row1288,GridEC.row798,GridEC.row1085,GridEC.row3166,GridEC.row1803,GridEC.row1000,GridEC.row2719,GridEC.row285,GridEC.row1784,GridEC.row2112,GridEC.row1247,GridEC.row2791,GridEC.row1267,GridEC.row1883], by decide +kernel⟩

end TailCertificate.ECFamilies
