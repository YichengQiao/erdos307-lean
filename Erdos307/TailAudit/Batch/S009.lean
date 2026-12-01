import Erdos307.TailAudit.Batch.L01B000
import Erdos307.TailAudit.Batch.L01B001
import Erdos307.TailAudit.Batch.L01B002
import Erdos307.TailAudit.Batch.L01B003
import Erdos307.TailAudit.Batch.L01B004
import Erdos307.TailAudit.Batch.L01B005
import Erdos307.TailAudit.Batch.L02B000
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S009 : List Nat := [1139227, 1200383, 1219129, 1230343, 1241573, 1244333, 1255279, 1281263, 1297217, 1359361, 1379509, 1403081, 1478861, 1479341, 1496641, 1498921, 1524361, 1592923, 1634417, 1639229, 1643827, 1653739, 1671139, 1687627, 1714441, 1720867, 1727683, 1741699, 1798409, 1867423, 1894213, 1982033, 2119211, 2144843, 2147107, 2223773, 2440573, 2441779, 2476511, 2570713, 2633447, 2651501, 2850079, 2892671, 2978783, 3033229, 3102331, 3114479, 3244441, 3248939, 3292217, 3361793, 3417977, 3533129, 3555779, 3570991, 3613523, 3651929, 3920359, 3949531, 4226939, 4245881, 4397207, 4431499]
theorem S009_ok : PrimeList S009 := primeCons prime_1139227 (primeCons prime_1200383 (primeCons prime_1219129 (primeCons prime_1230343 (primeCons prime_1241573 (primeCons prime_1244333 (primeCons prime_1255279 (primeCons prime_1281263 (primeCons prime_1297217 (primeCons prime_1359361 (primeCons prime_1379509 (primeCons prime_1403081 (primeCons prime_1478861 (primeCons prime_1479341 (primeCons prime_1496641 (primeCons prime_1498921 (primeCons prime_1524361 (primeCons prime_1592923 (primeCons prime_1634417 (primeCons prime_1639229 (primeCons prime_1643827 (primeCons prime_1653739 (primeCons prime_1671139 (primeCons prime_1687627 (primeCons prime_1714441 (primeCons prime_1720867 (primeCons prime_1727683 (primeCons prime_1741699 (primeCons prime_1798409 (primeCons prime_1867423 (primeCons prime_1894213 (primeCons prime_1982033 (primeCons prime_2119211 (primeCons prime_2144843 (primeCons prime_2147107 (primeCons prime_2223773 (primeCons prime_2440573 (primeCons prime_2441779 (primeCons prime_2476511 (primeCons prime_2570713 (primeCons prime_2633447 (primeCons prime_2651501 (primeCons prime_2850079 (primeCons prime_2892671 (primeCons prime_2978783 (primeCons prime_3033229 (primeCons prime_3102331 (primeCons prime_3114479 (primeCons prime_3244441 (primeCons prime_3248939 (primeCons prime_3292217 (primeCons prime_3361793 (primeCons prime_3417977 (primeCons prime_3533129 (primeCons prime_3555779 (primeCons prime_3570991 (primeCons prime_3613523 (primeCons prime_3651929 (primeCons prime_3920359 (primeCons prime_3949531 (primeCons prime_4226939 (primeCons prime_4245881 (primeCons prime_4397207 (primeCons prime_4431499 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
