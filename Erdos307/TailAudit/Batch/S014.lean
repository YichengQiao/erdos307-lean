import Erdos307.TailAudit.Batch.L01B015
import Erdos307.TailAudit.Batch.L01B016
import Erdos307.TailAudit.Batch.L01B017
import Erdos307.TailAudit.Batch.L02B002
import Erdos307.TailAudit.Batch.L02B003
import Erdos307.TailAudit.Batch.L03B000
import Erdos307.TailAudit.Batch.L04B000
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S014 : List Nat := [1356013801, 1432200391, 1448361833, 1450755181, 1510441159, 1561872899, 1566554839, 1587187169, 1628631833, 1681112519, 1695222041, 1707392149, 1751829529, 1816635383, 1831575023, 1982933297, 1988376629, 2006012521, 2006596541, 2273098357, 2352664597, 2382518989, 2404303093, 2488670147, 2524290973, 2529001577, 2603433433, 2612696167, 2631652963, 2663697601, 3064893683, 3082241131, 3140615029, 3167242571, 3190881433, 3257662169, 3475527577, 3800765273, 3818957039, 3842747081, 4036640539, 4068886763, 4133647547, 4260882793, 4334105683, 4540122893, 4554640073, 4574209141, 4934817067, 5040094729, 5092847699, 5282115281, 5304110267, 5498671331, 5596103837, 5663586377, 5859401539, 5948706107, 6448008601, 7121257541, 7137464387, 7142467271, 7260370123, 7798355347]
theorem S014_ok : PrimeList S014 := primeCons prime_1356013801 (primeCons prime_1432200391 (primeCons prime_1448361833 (primeCons prime_1450755181 (primeCons prime_1510441159 (primeCons prime_1561872899 (primeCons prime_1566554839 (primeCons prime_1587187169 (primeCons prime_1628631833 (primeCons prime_1681112519 (primeCons prime_1695222041 (primeCons prime_1707392149 (primeCons prime_1751829529 (primeCons prime_1816635383 (primeCons prime_1831575023 (primeCons prime_1982933297 (primeCons prime_1988376629 (primeCons prime_2006012521 (primeCons prime_2006596541 (primeCons prime_2273098357 (primeCons prime_2352664597 (primeCons prime_2382518989 (primeCons prime_2404303093 (primeCons prime_2488670147 (primeCons prime_2524290973 (primeCons prime_2529001577 (primeCons prime_2603433433 (primeCons prime_2612696167 (primeCons prime_2631652963 (primeCons prime_2663697601 (primeCons prime_3064893683 (primeCons prime_3082241131 (primeCons prime_3140615029 (primeCons prime_3167242571 (primeCons prime_3190881433 (primeCons prime_3257662169 (primeCons prime_3475527577 (primeCons prime_3800765273 (primeCons prime_3818957039 (primeCons prime_3842747081 (primeCons prime_4036640539 (primeCons prime_4068886763 (primeCons prime_4133647547 (primeCons prime_4260882793 (primeCons prime_4334105683 (primeCons prime_4540122893 (primeCons prime_4554640073 (primeCons prime_4574209141 (primeCons prime_4934817067 (primeCons prime_5040094729 (primeCons prime_5092847699 (primeCons prime_5282115281 (primeCons prime_5304110267 (primeCons prime_5498671331 (primeCons prime_5596103837 (primeCons prime_5663586377 (primeCons prime_5859401539 (primeCons prime_5948706107 (primeCons prime_6448008601 (primeCons prime_7121257541 (primeCons prime_7137464387 (primeCons prime_7142467271 (primeCons prime_7260370123 (primeCons prime_7798355347 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
