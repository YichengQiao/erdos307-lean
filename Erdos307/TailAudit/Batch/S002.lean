import Erdos307.TailAudit.Batch.L00B004
import Erdos307.TailAudit.Batch.L00B005
import Erdos307.TailAudit.Batch.L00B006
import Erdos307.TailAudit.Batch.L00B007
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S002 : List Nat := [1699, 1709, 1721, 1733, 1787, 1823, 1867, 1877, 1901, 1951, 1987, 2053, 2089, 2111, 2113, 2137, 2207, 2213, 2239, 2251, 2281, 2293, 2341, 2351, 2371, 2377, 2383, 2393, 2411, 2417, 2437, 2459, 2467, 2477, 2549, 2621, 2633, 2647, 2659, 2687, 2711, 2713, 2729, 2749, 2767, 2837, 2851, 2857, 2909, 2953, 2963, 2999, 3011, 3019, 3023, 3079, 3109, 3119, 3251, 3257, 3299, 3323, 3347, 3359]
theorem S002_ok : PrimeList S002 := primeCons prime_1699 (primeCons prime_1709 (primeCons prime_1721 (primeCons prime_1733 (primeCons prime_1787 (primeCons prime_1823 (primeCons prime_1867 (primeCons prime_1877 (primeCons prime_1901 (primeCons prime_1951 (primeCons prime_1987 (primeCons prime_2053 (primeCons prime_2089 (primeCons prime_2111 (primeCons prime_2113 (primeCons prime_2137 (primeCons prime_2207 (primeCons prime_2213 (primeCons prime_2239 (primeCons prime_2251 (primeCons prime_2281 (primeCons prime_2293 (primeCons prime_2341 (primeCons prime_2351 (primeCons prime_2371 (primeCons prime_2377 (primeCons prime_2383 (primeCons prime_2393 (primeCons prime_2411 (primeCons prime_2417 (primeCons prime_2437 (primeCons prime_2459 (primeCons prime_2467 (primeCons prime_2477 (primeCons prime_2549 (primeCons prime_2621 (primeCons prime_2633 (primeCons prime_2647 (primeCons prime_2659 (primeCons prime_2687 (primeCons prime_2711 (primeCons prime_2713 (primeCons prime_2729 (primeCons prime_2749 (primeCons prime_2767 (primeCons prime_2837 (primeCons prime_2851 (primeCons prime_2857 (primeCons prime_2909 (primeCons prime_2953 (primeCons prime_2963 (primeCons prime_2999 (primeCons prime_3011 (primeCons prime_3019 (primeCons prime_3023 (primeCons prime_3079 (primeCons prime_3109 (primeCons prime_3119 (primeCons prime_3251 (primeCons prime_3257 (primeCons prime_3299 (primeCons prime_3323 (primeCons prime_3347 (primeCons prime_3359 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
