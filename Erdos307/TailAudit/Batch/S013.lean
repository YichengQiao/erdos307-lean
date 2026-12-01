import Erdos307.TailAudit.Batch.L01B013
import Erdos307.TailAudit.Batch.L01B014
import Erdos307.TailAudit.Batch.L01B015
import Erdos307.TailAudit.Batch.L02B002
import Erdos307.TailAudit.Batch.L03B000
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S013 : List Nat := [330985913, 332956573, 335417603, 335825341, 343015807, 345072929, 348118403, 364260529, 373807019, 376456589, 384494939, 395445887, 395548493, 406253381, 416028869, 429376243, 436352369, 464146283, 494122093, 525050947, 533703497, 536168959, 561944429, 573153271, 579833561, 585419519, 594107071, 604885711, 623574403, 633837613, 678120899, 683849417, 736177069, 747257317, 756014551, 767042501, 770034341, 840487441, 844012007, 875916289, 885674269, 908509099, 914167151, 947624473, 957096691, 958222673, 965596613, 989128423, 1008974027, 1015404671, 1075914533, 1097109737, 1113132563, 1121954539, 1125083191, 1163857073, 1180600829, 1218679199, 1247349101, 1252595711, 1262152613, 1269314419, 1288820461, 1331267087]
theorem S013_ok : PrimeList S013 := primeCons prime_330985913 (primeCons prime_332956573 (primeCons prime_335417603 (primeCons prime_335825341 (primeCons prime_343015807 (primeCons prime_345072929 (primeCons prime_348118403 (primeCons prime_364260529 (primeCons prime_373807019 (primeCons prime_376456589 (primeCons prime_384494939 (primeCons prime_395445887 (primeCons prime_395548493 (primeCons prime_406253381 (primeCons prime_416028869 (primeCons prime_429376243 (primeCons prime_436352369 (primeCons prime_464146283 (primeCons prime_494122093 (primeCons prime_525050947 (primeCons prime_533703497 (primeCons prime_536168959 (primeCons prime_561944429 (primeCons prime_573153271 (primeCons prime_579833561 (primeCons prime_585419519 (primeCons prime_594107071 (primeCons prime_604885711 (primeCons prime_623574403 (primeCons prime_633837613 (primeCons prime_678120899 (primeCons prime_683849417 (primeCons prime_736177069 (primeCons prime_747257317 (primeCons prime_756014551 (primeCons prime_767042501 (primeCons prime_770034341 (primeCons prime_840487441 (primeCons prime_844012007 (primeCons prime_875916289 (primeCons prime_885674269 (primeCons prime_908509099 (primeCons prime_914167151 (primeCons prime_947624473 (primeCons prime_957096691 (primeCons prime_958222673 (primeCons prime_965596613 (primeCons prime_989128423 (primeCons prime_1008974027 (primeCons prime_1015404671 (primeCons prime_1075914533 (primeCons prime_1097109737 (primeCons prime_1113132563 (primeCons prime_1121954539 (primeCons prime_1125083191 (primeCons prime_1163857073 (primeCons prime_1180600829 (primeCons prime_1218679199 (primeCons prime_1247349101 (primeCons prime_1252595711 (primeCons prime_1262152613 (primeCons prime_1269314419 (primeCons prime_1288820461 (primeCons prime_1331267087 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
