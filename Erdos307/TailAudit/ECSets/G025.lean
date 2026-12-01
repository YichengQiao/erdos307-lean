import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2765
import Erdos307.TailAudit.GridEC.R1504
import Erdos307.TailAudit.GridEC.R0551
import Erdos307.TailAudit.GridEC.R1778
import Erdos307.TailAudit.GridEC.R1248
import Erdos307.TailAudit.GridEC.R1446
import Erdos307.TailAudit.GridEC.R3588
import Erdos307.TailAudit.GridEC.R1556
import Erdos307.TailAudit.GridEC.R0900
import Erdos307.TailAudit.GridEC.R2758
import Erdos307.TailAudit.GridEC.R2632
import Erdos307.TailAudit.GridEC.R0069
import Erdos307.TailAudit.GridEC.R2213
import Erdos307.TailAudit.GridEC.R0733
import Erdos307.TailAudit.GridEC.R1433
import Erdos307.TailAudit.GridEC.R2518

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g025 : Group := ⟨[GridEC.row2765,GridEC.row1504,GridEC.row551,GridEC.row1778,GridEC.row1248,GridEC.row1446,GridEC.row3588,GridEC.row1556,GridEC.row900,GridEC.row2758,GridEC.row2632,GridEC.row69,GridEC.row2213,GridEC.row733,GridEC.row1433,GridEC.row2518], by decide +kernel⟩

end TailCertificate.ECFamilies
