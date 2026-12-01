import Erdos307.TailAudit.Batch.L00B007
import Erdos307.TailAudit.Batch.L00B008
import Erdos307.TailAudit.Batch.L00B009
import Erdos307.TailAudit.Batch.L00B010
import Erdos307.TailAudit.Batch.L00B011
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S003 : List Nat := [3389, 3391, 3407, 3491, 3559, 3623, 3637, 3643, 3659, 3709, 3739, 3767, 3803, 3851, 3889, 3947, 3989, 4013, 4127, 4201, 4211, 4289, 4409, 4441, 4517, 4603, 4639, 4703, 4733, 4793, 4909, 4933, 4973, 5003, 5113, 5237, 5279, 5303, 5393, 5441, 5647, 5653, 5843, 5939, 6053, 6079, 6101, 6287, 6353, 6451, 6529, 6547, 6571, 6659, 6691, 6737, 6899, 6947, 7193, 7307, 7321, 7573, 7741, 7877]
theorem S003_ok : PrimeList S003 := primeCons prime_3389 (primeCons prime_3391 (primeCons prime_3407 (primeCons prime_3491 (primeCons prime_3559 (primeCons prime_3623 (primeCons prime_3637 (primeCons prime_3643 (primeCons prime_3659 (primeCons prime_3709 (primeCons prime_3739 (primeCons prime_3767 (primeCons prime_3803 (primeCons prime_3851 (primeCons prime_3889 (primeCons prime_3947 (primeCons prime_3989 (primeCons prime_4013 (primeCons prime_4127 (primeCons prime_4201 (primeCons prime_4211 (primeCons prime_4289 (primeCons prime_4409 (primeCons prime_4441 (primeCons prime_4517 (primeCons prime_4603 (primeCons prime_4639 (primeCons prime_4703 (primeCons prime_4733 (primeCons prime_4793 (primeCons prime_4909 (primeCons prime_4933 (primeCons prime_4973 (primeCons prime_5003 (primeCons prime_5113 (primeCons prime_5237 (primeCons prime_5279 (primeCons prime_5303 (primeCons prime_5393 (primeCons prime_5441 (primeCons prime_5647 (primeCons prime_5653 (primeCons prime_5843 (primeCons prime_5939 (primeCons prime_6053 (primeCons prime_6079 (primeCons prime_6101 (primeCons prime_6287 (primeCons prime_6353 (primeCons prime_6451 (primeCons prime_6529 (primeCons prime_6547 (primeCons prime_6571 (primeCons prime_6659 (primeCons prime_6691 (primeCons prime_6737 (primeCons prime_6899 (primeCons prime_6947 (primeCons prime_7193 (primeCons prime_7307 (primeCons prime_7321 (primeCons prime_7573 (primeCons prime_7741 (primeCons prime_7877 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
