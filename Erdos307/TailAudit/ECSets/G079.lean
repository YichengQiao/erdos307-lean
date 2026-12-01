import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2167
import Erdos307.TailAudit.GridEC.R1910
import Erdos307.TailAudit.GridEC.R1997
import Erdos307.TailAudit.GridEC.R0291
import Erdos307.TailAudit.GridEC.R2822
import Erdos307.TailAudit.GridEC.R3558
import Erdos307.TailAudit.GridEC.R0284
import Erdos307.TailAudit.GridEC.R1476
import Erdos307.TailAudit.GridEC.R2013
import Erdos307.TailAudit.GridEC.R1874
import Erdos307.TailAudit.GridEC.R3143
import Erdos307.TailAudit.GridEC.R1516
import Erdos307.TailAudit.GridEC.R1440
import Erdos307.TailAudit.GridEC.R0601
import Erdos307.TailAudit.GridEC.R1482
import Erdos307.TailAudit.GridEC.R1905

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g079 : Group := ⟨[GridEC.row2167,GridEC.row1910,GridEC.row1997,GridEC.row291,GridEC.row2822,GridEC.row3558,GridEC.row284,GridEC.row1476,GridEC.row2013,GridEC.row1874,GridEC.row3143,GridEC.row1516,GridEC.row1440,GridEC.row601,GridEC.row1482,GridEC.row1905], by decide +kernel⟩

end TailCertificate.ECFamilies
