import Erdos307.TailAudit.Batch.L00B002
import Erdos307.TailAudit.Batch.L00B003
import Erdos307.TailAudit.Batch.L00B004
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S001 : List Nat := [773, 809, 811, 821, 823, 827, 853, 859, 863, 877, 881, 883, 887, 911, 929, 953, 983, 991, 997, 1009, 1019, 1031, 1033, 1039, 1091, 1093, 1097, 1103, 1109, 1129, 1153, 1163, 1171, 1187, 1217, 1229, 1231, 1237, 1289, 1301, 1303, 1307, 1361, 1381, 1429, 1447, 1451, 1459, 1471, 1483, 1487, 1489, 1493, 1511, 1559, 1571, 1583, 1597, 1607, 1613, 1619, 1627, 1637, 1669]
theorem S001_ok : PrimeList S001 := primeCons prime_773 (primeCons prime_809 (primeCons prime_811 (primeCons prime_821 (primeCons prime_823 (primeCons prime_827 (primeCons prime_853 (primeCons prime_859 (primeCons prime_863 (primeCons prime_877 (primeCons prime_881 (primeCons prime_883 (primeCons prime_887 (primeCons prime_911 (primeCons prime_929 (primeCons prime_953 (primeCons prime_983 (primeCons prime_991 (primeCons prime_997 (primeCons prime_1009 (primeCons prime_1019 (primeCons prime_1031 (primeCons prime_1033 (primeCons prime_1039 (primeCons prime_1091 (primeCons prime_1093 (primeCons prime_1097 (primeCons prime_1103 (primeCons prime_1109 (primeCons prime_1129 (primeCons prime_1153 (primeCons prime_1163 (primeCons prime_1171 (primeCons prime_1187 (primeCons prime_1217 (primeCons prime_1229 (primeCons prime_1231 (primeCons prime_1237 (primeCons prime_1289 (primeCons prime_1301 (primeCons prime_1303 (primeCons prime_1307 (primeCons prime_1361 (primeCons prime_1381 (primeCons prime_1429 (primeCons prime_1447 (primeCons prime_1451 (primeCons prime_1459 (primeCons prime_1471 (primeCons prime_1483 (primeCons prime_1487 (primeCons prime_1489 (primeCons prime_1493 (primeCons prime_1511 (primeCons prime_1559 (primeCons prime_1571 (primeCons prime_1583 (primeCons prime_1597 (primeCons prime_1607 (primeCons prime_1613 (primeCons prime_1619 (primeCons prime_1627 (primeCons prime_1637 (primeCons prime_1669 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
