import Erdos307.TailAudit.Batch.L00B015
import Erdos307.TailAudit.Batch.L00B016
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B018
import Erdos307.TailAudit.Batch.L00B019
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S005 : List Nat := [17909, 17971, 18371, 18433, 18481, 18617, 18947, 19139, 19231, 19447, 19463, 20347, 20411, 20611, 22109, 22189, 22739, 22769, 23417, 23557, 23753, 23893, 23929, 24001, 24547, 24697, 24859, 25097, 25603, 25639, 26209, 26459, 26573, 27743, 28927, 29399, 30181, 30493, 30553, 32359, 33199, 34157, 34361, 34673, 34847, 35983, 36467, 36643, 36739, 36887, 37861, 38723, 39089, 39107, 39607, 40237, 40459, 40829, 40949, 41597, 42223, 43781, 44383, 44777]
theorem S005_ok : PrimeList S005 := primeCons prime_17909 (primeCons prime_17971 (primeCons prime_18371 (primeCons prime_18433 (primeCons prime_18481 (primeCons prime_18617 (primeCons prime_18947 (primeCons prime_19139 (primeCons prime_19231 (primeCons prime_19447 (primeCons prime_19463 (primeCons prime_20347 (primeCons prime_20411 (primeCons prime_20611 (primeCons prime_22109 (primeCons prime_22189 (primeCons prime_22739 (primeCons prime_22769 (primeCons prime_23417 (primeCons prime_23557 (primeCons prime_23753 (primeCons prime_23893 (primeCons prime_23929 (primeCons prime_24001 (primeCons prime_24547 (primeCons prime_24697 (primeCons prime_24859 (primeCons prime_25097 (primeCons prime_25603 (primeCons prime_25639 (primeCons prime_26209 (primeCons prime_26459 (primeCons prime_26573 (primeCons prime_27743 (primeCons prime_28927 (primeCons prime_29399 (primeCons prime_30181 (primeCons prime_30493 (primeCons prime_30553 (primeCons prime_32359 (primeCons prime_33199 (primeCons prime_34157 (primeCons prime_34361 (primeCons prime_34673 (primeCons prime_34847 (primeCons prime_35983 (primeCons prime_36467 (primeCons prime_36643 (primeCons prime_36739 (primeCons prime_36887 (primeCons prime_37861 (primeCons prime_38723 (primeCons prime_39089 (primeCons prime_39107 (primeCons prime_39607 (primeCons prime_40237 (primeCons prime_40459 (primeCons prime_40829 (primeCons prime_40949 (primeCons prime_41597 (primeCons prime_42223 (primeCons prime_43781 (primeCons prime_44383 (primeCons prime_44777 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
