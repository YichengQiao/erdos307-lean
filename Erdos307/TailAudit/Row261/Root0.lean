import Erdos307.TailAudit.Row261.Pilot

namespace TailCertificate.Row261
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem blocks0 : (List.range 10).all (fun j => block minus plus d cap minus r0 (j*512) 512) = true := by decide +kernel

end TailCertificate.Row261
