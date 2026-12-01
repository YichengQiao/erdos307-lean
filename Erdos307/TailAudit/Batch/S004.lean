import Erdos307.TailAudit.Batch.L00B011
import Erdos307.TailAudit.Batch.L00B012
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B014
import Erdos307.TailAudit.Batch.L00B015
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S004 : List Nat := [8039, 8053, 8161, 8191, 8209, 8293, 8429, 8513, 8713, 9007, 9043, 9157, 9241, 9277, 9341, 9467, 9473, 9491, 9497, 9661, 9871, 9883, 10061, 10151, 10177, 10651, 10733, 10889, 10939, 11171, 11243, 11471, 11549, 11657, 11789, 11887, 11927, 11969, 12479, 12757, 12889, 13049, 13103, 13553, 13829, 13859, 13903, 13933, 14149, 14327, 14461, 14537, 15013, 15277, 15467, 15901, 15937, 16301, 16381, 16649, 16741, 17053, 17443, 17827]
theorem S004_ok : PrimeList S004 := primeCons prime_8039 (primeCons prime_8053 (primeCons prime_8161 (primeCons prime_8191 (primeCons prime_8209 (primeCons prime_8293 (primeCons prime_8429 (primeCons prime_8513 (primeCons prime_8713 (primeCons prime_9007 (primeCons prime_9043 (primeCons prime_9157 (primeCons prime_9241 (primeCons prime_9277 (primeCons prime_9341 (primeCons prime_9467 (primeCons prime_9473 (primeCons prime_9491 (primeCons prime_9497 (primeCons prime_9661 (primeCons prime_9871 (primeCons prime_9883 (primeCons prime_10061 (primeCons prime_10151 (primeCons prime_10177 (primeCons prime_10651 (primeCons prime_10733 (primeCons prime_10889 (primeCons prime_10939 (primeCons prime_11171 (primeCons prime_11243 (primeCons prime_11471 (primeCons prime_11549 (primeCons prime_11657 (primeCons prime_11789 (primeCons prime_11887 (primeCons prime_11927 (primeCons prime_11969 (primeCons prime_12479 (primeCons prime_12757 (primeCons prime_12889 (primeCons prime_13049 (primeCons prime_13103 (primeCons prime_13553 (primeCons prime_13829 (primeCons prime_13859 (primeCons prime_13903 (primeCons prime_13933 (primeCons prime_14149 (primeCons prime_14327 (primeCons prime_14461 (primeCons prime_14537 (primeCons prime_15013 (primeCons prime_15277 (primeCons prime_15467 (primeCons prime_15901 (primeCons prime_15937 (primeCons prime_16301 (primeCons prime_16381 (primeCons prime_16649 (primeCons prime_16741 (primeCons prime_17053 (primeCons prime_17443 (primeCons prime_17827 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
