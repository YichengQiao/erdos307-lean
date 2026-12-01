import Erdos307.TailAudit.ECGroup
import Erdos307.TailAudit.GridEC.R2269
import Erdos307.TailAudit.GridEC.R1740
import Erdos307.TailAudit.GridEC.R2137
import Erdos307.TailAudit.GridEC.R0357
import Erdos307.TailAudit.GridEC.R1743
import Erdos307.TailAudit.GridEC.R0252
import Erdos307.TailAudit.GridEC.R1426
import Erdos307.TailAudit.GridEC.R2866
import Erdos307.TailAudit.GridEC.R1713
import Erdos307.TailAudit.GridEC.R2875
import Erdos307.TailAudit.GridEC.R0094
import Erdos307.TailAudit.GridEC.R3663
import Erdos307.TailAudit.GridEC.R2405
import Erdos307.TailAudit.GridEC.R2126
import Erdos307.TailAudit.GridEC.R2451
import Erdos307.TailAudit.GridEC.R1980

namespace TailCertificate.ECFamilies
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def g013 : Group := ⟨[GridEC.row2269,GridEC.row1740,GridEC.row2137,GridEC.row357,GridEC.row1743,GridEC.row252,GridEC.row1426,GridEC.row2866,GridEC.row1713,GridEC.row2875,GridEC.row94,GridEC.row3663,GridEC.row2405,GridEC.row2126,GridEC.row2451,GridEC.row1980], by decide +kernel⟩

end TailCertificate.ECFamilies
