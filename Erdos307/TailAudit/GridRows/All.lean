import Erdos307.TailAudit.GridRows.G000
import Erdos307.TailAudit.GridRows.G001
import Erdos307.TailAudit.GridRows.G002
import Erdos307.TailAudit.GridRows.G003
import Erdos307.TailAudit.GridRows.G004
import Erdos307.TailAudit.GridRows.G005
import Erdos307.TailAudit.GridRows.G006
import Erdos307.TailAudit.GridRows.G007
import Erdos307.TailAudit.GridRows.G008
import Erdos307.TailAudit.GridRows.G009
import Erdos307.TailAudit.GridRows.G010

namespace TailCertificate.GridRows
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def all : List GridRow := ([g000,g001,g002,g003,g004,g005,g006,g007,g008,g009,g010] : List (List GridRow)).flatten
theorem ids : all.map GridRow.id = [1, 54, 101, 114, 290, 305, 389, 413, 583, 600, 610, 701, 711, 775, 801, 804, 819, 850, 919, 956, 966, 1052, 1060, 1093, 1174, 1211, 1224, 1225, 1289, 1341, 1364, 1571, 1603, 1627, 1634, 1637, 1673, 1718, 1862, 1880, 1921, 2069, 2093, 2222, 2290, 2304, 2425, 2439, 2533, 2900, 2902, 2926, 3020, 3089, 3185, 3235, 3252, 3282, 3310, 3330, 3419, 3425] := by decide
theorem distinct : (all.map GridRow.id).Nodup := by rw [ids]; decide
theorem count : all.length = 62 := by decide
theorem excluded {r : GridRow} (_ : r ∈ all) (q : Nat) : ¬ NatTail r.plus r.minus r.d q :=
  r.excluded q
end TailCertificate.GridRows
