import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R1878
import Erdos307.TailAudit.GridEC.R1572
import Erdos307.TailAudit.GridEC.R0803
import Erdos307.TailAudit.GridEC.R3376
import Erdos307.TailAudit.GridEC.R1039
import Erdos307.TailAudit.GridEC.R2292
import Erdos307.TailAudit.GridEC.R0382
import Erdos307.TailAudit.GridEC.R1969
import Erdos307.TailAudit.GridEC.R3290
import Erdos307.TailAudit.GridEC.R3451
import Erdos307.TailAudit.GridEC.R2869
import Erdos307.TailAudit.GridEC.R3390
import Erdos307.TailAudit.GridEC.R2498
import Erdos307.TailAudit.GridEC.R3422
import Erdos307.TailAudit.GridEC.R0436
import Erdos307.TailAudit.GridEC.R1898

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g056 : Group := ⟨[GridEC.row1878,GridEC.row1572,GridEC.row803,GridEC.row3376,GridEC.row1039,GridEC.row2292,GridEC.row382,GridEC.row1969,GridEC.row3290,GridEC.row3451,GridEC.row2869,GridEC.row3390,GridEC.row2498,GridEC.row3422,GridEC.row436,GridEC.row1898], by decide +kernel⟩

end TailCertificate.ECFamilies
