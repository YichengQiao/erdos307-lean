import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R0978
import Erdos307.TailAudit.GridEC.R2712
import Erdos307.TailAudit.GridEC.R3653
import Erdos307.TailAudit.GridEC.R1638
import Erdos307.TailAudit.GridEC.R3481
import Erdos307.TailAudit.GridEC.R1658
import Erdos307.TailAudit.GridEC.R0965
import Erdos307.TailAudit.GridEC.R1938
import Erdos307.TailAudit.GridEC.R3186
import Erdos307.TailAudit.GridEC.R2609
import Erdos307.TailAudit.GridEC.R1026
import Erdos307.TailAudit.GridEC.R1550
import Erdos307.TailAudit.GridEC.R0975
import Erdos307.TailAudit.GridEC.R0998
import Erdos307.TailAudit.GridEC.R2501
import Erdos307.TailAudit.GridEC.R0958

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g011 : Group := ⟨[GridEC.row978,GridEC.row2712,GridEC.row3653,GridEC.row1638,GridEC.row3481,GridEC.row1658,GridEC.row965,GridEC.row1938,GridEC.row3186,GridEC.row2609,GridEC.row1026,GridEC.row1550,GridEC.row975,GridEC.row998,GridEC.row2501,GridEC.row958], by decide +kernel⟩

end TailCertificate.ECFamilies
