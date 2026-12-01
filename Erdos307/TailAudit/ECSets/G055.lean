import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1680
import Erdos307.TailAudit.GridEC.R0032
import Erdos307.TailAudit.GridEC.R2865
import Erdos307.TailAudit.GridEC.R0208
import Erdos307.TailAudit.GridEC.R1314
import Erdos307.TailAudit.GridEC.R1049
import Erdos307.TailAudit.GridEC.R0808
import Erdos307.TailAudit.GridEC.R2537
import Erdos307.TailAudit.GridEC.R1657
import Erdos307.TailAudit.GridEC.R0549
import Erdos307.TailAudit.GridEC.R0428
import Erdos307.TailAudit.GridEC.R1848
import Erdos307.TailAudit.GridEC.R0393
import Erdos307.TailAudit.GridEC.R0911
import Erdos307.TailAudit.GridEC.R2698
import Erdos307.TailAudit.GridEC.R1589

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g055 : Group := ⟨[GridEC.row1680,GridEC.row32,GridEC.row2865,GridEC.row208,GridEC.row1314,GridEC.row1049,GridEC.row808,GridEC.row2537,GridEC.row1657,GridEC.row549,GridEC.row428,GridEC.row1848,GridEC.row393,GridEC.row911,GridEC.row2698,GridEC.row1589], by decide +kernel⟩

end TailCertificate.ECFamilies
