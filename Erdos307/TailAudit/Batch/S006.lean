import Erdos307.TailAudit.Batch.L00B019
import Erdos307.TailAudit.Batch.L00B020
import Erdos307.TailAudit.Batch.L00B021
import Erdos307.TailAudit.Batch.L00B022
import Erdos307.TailAudit.Batch.L00B023
import Erdos307.TailAudit.Batch.L00B024
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S006 : List Nat := [44851, 44893, 45433, 45481, 45827, 45953, 46199, 47221, 47969, 49417, 49927, 50671, 51647, 53003, 53087, 54767, 56053, 57649, 59233, 60497, 60757, 61231, 61781, 64223, 65551, 67247, 67939, 69143, 69341, 70321, 71339, 71999, 72043, 72221, 75989, 76963, 81023, 84307, 84421, 84673, 85487, 85661, 86197, 86501, 87103, 88937, 89237, 91571, 92237, 92927, 93059, 93871, 93983, 94483, 94993, 95701, 96997, 98221, 98369, 99761, 100271, 101749, 104479, 107227]
theorem S006_ok : PrimeList S006 := primeCons prime_44851 (primeCons prime_44893 (primeCons prime_45433 (primeCons prime_45481 (primeCons prime_45827 (primeCons prime_45953 (primeCons prime_46199 (primeCons prime_47221 (primeCons prime_47969 (primeCons prime_49417 (primeCons prime_49927 (primeCons prime_50671 (primeCons prime_51647 (primeCons prime_53003 (primeCons prime_53087 (primeCons prime_54767 (primeCons prime_56053 (primeCons prime_57649 (primeCons prime_59233 (primeCons prime_60497 (primeCons prime_60757 (primeCons prime_61231 (primeCons prime_61781 (primeCons prime_64223 (primeCons prime_65551 (primeCons prime_67247 (primeCons prime_67939 (primeCons prime_69143 (primeCons prime_69341 (primeCons prime_70321 (primeCons prime_71339 (primeCons prime_71999 (primeCons prime_72043 (primeCons prime_72221 (primeCons prime_75989 (primeCons prime_76963 (primeCons prime_81023 (primeCons prime_84307 (primeCons prime_84421 (primeCons prime_84673 (primeCons prime_85487 (primeCons prime_85661 (primeCons prime_86197 (primeCons prime_86501 (primeCons prime_87103 (primeCons prime_88937 (primeCons prime_89237 (primeCons prime_91571 (primeCons prime_92237 (primeCons prime_92927 (primeCons prime_93059 (primeCons prime_93871 (primeCons prime_93983 (primeCons prime_94483 (primeCons prime_94993 (primeCons prime_95701 (primeCons prime_96997 (primeCons prime_98221 (primeCons prime_98369 (primeCons prime_99761 (primeCons prime_100271 (primeCons prime_101749 (primeCons prime_104479 (primeCons prime_107227 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
