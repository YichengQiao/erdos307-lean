import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R3344
import Erdos307.TailAudit.GridEC.R1664
import Erdos307.TailAudit.GridEC.R1917
import Erdos307.TailAudit.GridEC.R1004
import Erdos307.TailAudit.GridEC.R2283
import Erdos307.TailAudit.GridEC.R2492
import Erdos307.TailAudit.GridEC.R0662
import Erdos307.TailAudit.GridEC.R2434
import Erdos307.TailAudit.GridEC.R1339
import Erdos307.TailAudit.GridEC.R0925
import Erdos307.TailAudit.GridEC.R2732
import Erdos307.TailAudit.GridEC.R1583
import Erdos307.TailAudit.GridEC.R0220
import Erdos307.TailAudit.GridEC.R0040
import Erdos307.TailAudit.GridEC.R3300
import Erdos307.TailAudit.GridEC.R0463

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g000 : Group := ⟨[GridEC.row3344,GridEC.row1664,GridEC.row1917,GridEC.row1004,GridEC.row2283,GridEC.row2492,GridEC.row662,GridEC.row2434,GridEC.row1339,GridEC.row925,GridEC.row2732,GridEC.row1583,GridEC.row220,GridEC.row40,GridEC.row3300,GridEC.row463], by decide +kernel⟩

end TailCertificate.ECFamilies
