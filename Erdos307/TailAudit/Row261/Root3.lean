import Erdos307.TailAudit.Row261.Data

namespace TailCertificate.Row261
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem blocks3 : (List.range 10).all (fun j => block minus plus d cap minus r3 (j*512) 512) = true := by decide +kernel

end TailCertificate.Row261
