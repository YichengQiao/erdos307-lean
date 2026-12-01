import Erdos307.TailAudit.GridExtra.G000
import Erdos307.TailAudit.GridExtra.G001
import Erdos307.TailAudit.GridExtra.G002
import Erdos307.TailAudit.GridExtra.G003
import Erdos307.TailAudit.GridExtra.G004
import Erdos307.TailAudit.GridExtra.G005
import Erdos307.TailAudit.GridExtra.G006
import Erdos307.TailAudit.GridExtra.G007
import Erdos307.TailAudit.GridExtra.G008
import Erdos307.TailAudit.GridExtra.G009
import Erdos307.TailAudit.GridExtra.G010
import Erdos307.TailAudit.GridExtra.G011
import Erdos307.TailAudit.GridExtra.G012
import Erdos307.TailAudit.GridExtra.G013
import Erdos307.TailAudit.GridExtra.G014
import Erdos307.TailAudit.GridExtra.G015
import Erdos307.TailAudit.GridExtra.G016
import Erdos307.TailAudit.GridExtra.G017
import Erdos307.TailAudit.GridExtra.G018
import Erdos307.TailAudit.GridExtra.G019
import Erdos307.TailAudit.GridExtra.G020
import Erdos307.TailAudit.GridExtra.G021
import Erdos307.TailAudit.GridExtra.G022
import Erdos307.TailAudit.GridExtra.G023
import Erdos307.TailAudit.GridExtra.G024
import Erdos307.TailAudit.GridExtra.G025
import Erdos307.TailAudit.GridExtra.G026
import Erdos307.TailAudit.GridExtra.G027
import Erdos307.TailAudit.GridExtra.G028
import Erdos307.TailAudit.GridExtra.G029
import Erdos307.TailAudit.GridExtra.G030
import Erdos307.TailAudit.GridExtra.G031
import Erdos307.TailAudit.GridExtra.G032
import Erdos307.TailAudit.GridExtra.G033
import Erdos307.TailAudit.GridExtra.G034

namespace TailCertificate.GridExtra
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def all : List GridRow := ([g000,g001,g002,g003,g004,g005,g006,g007,g008,g009,g010,g011,g012,g013,g014,g015,g016,g017,g018,g019,g020,g021,g022,g023,g024,g025,g026,g027,g028,g029,g030,g031,g032,g033,g034] : List (List GridRow)).flatten
theorem ids : all.map GridRow.id = [17, 26, 34, 57, 63, 85, 113, 127, 198, 232, 239, 243, 281, 287, 308, 310, 317, 321, 355, 370, 400, 420, 451, 466, 468, 480, 495, 500, 536, 598, 599, 607, 624, 632, 738, 771, 812, 813, 824, 827, 836, 863, 872, 905, 923, 936, 951, 1002, 1008, 1013, 1017, 1021, 1023, 1024, 1050, 1107, 1130, 1139, 1162, 1171, 1212, 1231, 1260, 1310, 1326, 1350, 1372, 1379, 1387, 1400, 1404, 1408, 1413, 1442, 1468, 1473, 1487, 1498, 1508, 1513, 1532, 1562, 1593, 1600, 1607, 1650, 1653, 1654, 1660, 1688, 1702, 1721, 1728, 1752, 1753, 1761, 1781, 1816, 1838, 1859, 1864, 1887, 1894, 1902, 1940, 1945, 1963, 1995, 2017, 2060, 2106, 2114, 2140, 2173, 2186, 2195, 2205, 2211, 2237, 2253, 2263, 2273, 2282, 2291, 2334, 2344, 2359, 2360, 2362, 2364, 2379, 2392, 2401, 2416, 2420, 2452, 2465, 2503, 2523, 2530, 2560, 2565, 2599, 2607, 2635, 2659, 2670, 2697, 2699, 2700, 2715, 2725, 2729, 2738, 2749, 2753, 2778, 2804, 2805, 2858, 2882, 2903, 2906, 2909, 2912, 2931, 2960, 2974, 2996, 2997, 3002, 3005, 3012, 3040, 3052, 3067, 3104, 3126, 3195, 3229, 3265, 3275, 3294, 3327, 3331, 3338, 3340, 3356, 3365, 3373, 3465, 3468, 3474, 3480, 3489, 3502, 3528, 3533, 3555, 3562, 3598, 3620, 3637, 3646, 3659, 3674, 3690, 3695] := by decide
theorem distinct : (all.map GridRow.id).Nodup := by rw [ids]; decide
theorem count : all.length = 208 := by decide
theorem excluded {r : GridRow} (_ : r ∈ all) (q : Nat) : ¬ NatTail r.plus r.minus r.d q :=
  r.excluded q
end TailCertificate.GridExtra
