import Erdos307.TailAudit.Batch.L00B030
import Erdos307.TailAudit.Batch.L00B031
import Erdos307.TailAudit.Batch.L00B032
import Erdos307.TailAudit.Batch.L00B033
import Erdos307.TailAudit.Batch.L01B000
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S008 : List Nat := [394993, 397181, 398933, 400931, 402823, 411491, 414017, 424481, 430921, 433963, 435503, 439661, 454151, 460637, 461051, 461569, 495211, 498907, 518813, 520913, 520921, 524701, 531457, 533317, 535943, 551129, 554179, 560531, 569071, 596737, 603931, 610301, 634703, 641287, 650227, 653267, 664253, 701047, 720653, 730879, 732029, 736787, 765949, 771961, 777269, 788009, 816019, 820223, 821677, 859051, 877169, 897137, 901009, 932537, 963689, 982559, 996967, 1003193, 1028873, 1030069, 1041269, 1058383, 1079609, 1111183]
theorem S008_ok : PrimeList S008 := primeCons prime_394993 (primeCons prime_397181 (primeCons prime_398933 (primeCons prime_400931 (primeCons prime_402823 (primeCons prime_411491 (primeCons prime_414017 (primeCons prime_424481 (primeCons prime_430921 (primeCons prime_433963 (primeCons prime_435503 (primeCons prime_439661 (primeCons prime_454151 (primeCons prime_460637 (primeCons prime_461051 (primeCons prime_461569 (primeCons prime_495211 (primeCons prime_498907 (primeCons prime_518813 (primeCons prime_520913 (primeCons prime_520921 (primeCons prime_524701 (primeCons prime_531457 (primeCons prime_533317 (primeCons prime_535943 (primeCons prime_551129 (primeCons prime_554179 (primeCons prime_560531 (primeCons prime_569071 (primeCons prime_596737 (primeCons prime_603931 (primeCons prime_610301 (primeCons prime_634703 (primeCons prime_641287 (primeCons prime_650227 (primeCons prime_653267 (primeCons prime_664253 (primeCons prime_701047 (primeCons prime_720653 (primeCons prime_730879 (primeCons prime_732029 (primeCons prime_736787 (primeCons prime_765949 (primeCons prime_771961 (primeCons prime_777269 (primeCons prime_788009 (primeCons prime_816019 (primeCons prime_820223 (primeCons prime_821677 (primeCons prime_859051 (primeCons prime_877169 (primeCons prime_897137 (primeCons prime_901009 (primeCons prime_932537 (primeCons prime_963689 (primeCons prime_982559 (primeCons prime_996967 (primeCons prime_1003193 (primeCons prime_1028873 (primeCons prime_1030069 (primeCons prime_1041269 (primeCons prime_1058383 (primeCons prime_1079609 (primeCons prime_1111183 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
