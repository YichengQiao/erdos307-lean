import Erdos307.TailAudit.Batch.L01B005
import Erdos307.TailAudit.Batch.L01B006
import Erdos307.TailAudit.Batch.L01B007
import Erdos307.TailAudit.Batch.L01B008
import Erdos307.TailAudit.Batch.L02B000
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S010 : List Nat := [4524097, 4602187, 4694017, 4697809, 4812191, 4879957, 4888913, 5310497, 5310931, 5474977, 5647633, 5712247, 5743627, 5920429, 6028793, 6256469, 6435449, 6676711, 6685477, 6761779, 6778943, 7159843, 7207301, 7281947, 7301137, 8002243, 8038783, 8109859, 8204843, 8391223, 8533297, 8578039, 8616499, 8630231, 8894681, 9255203, 9557747, 9646541, 9765181, 9978547, 10038001, 10062851, 10513067, 10664371, 10775953, 10970159, 10988711, 11632679, 11698009, 11794093, 11845577, 12346511, 12359069, 12583609, 12622073, 13318223, 13959247, 14115749, 14338553, 14493821, 14525783, 14528603, 14695451, 14934607]
theorem S010_ok : PrimeList S010 := primeCons prime_4524097 (primeCons prime_4602187 (primeCons prime_4694017 (primeCons prime_4697809 (primeCons prime_4812191 (primeCons prime_4879957 (primeCons prime_4888913 (primeCons prime_5310497 (primeCons prime_5310931 (primeCons prime_5474977 (primeCons prime_5647633 (primeCons prime_5712247 (primeCons prime_5743627 (primeCons prime_5920429 (primeCons prime_6028793 (primeCons prime_6256469 (primeCons prime_6435449 (primeCons prime_6676711 (primeCons prime_6685477 (primeCons prime_6761779 (primeCons prime_6778943 (primeCons prime_7159843 (primeCons prime_7207301 (primeCons prime_7281947 (primeCons prime_7301137 (primeCons prime_8002243 (primeCons prime_8038783 (primeCons prime_8109859 (primeCons prime_8204843 (primeCons prime_8391223 (primeCons prime_8533297 (primeCons prime_8578039 (primeCons prime_8616499 (primeCons prime_8630231 (primeCons prime_8894681 (primeCons prime_9255203 (primeCons prime_9557747 (primeCons prime_9646541 (primeCons prime_9765181 (primeCons prime_9978547 (primeCons prime_10038001 (primeCons prime_10062851 (primeCons prime_10513067 (primeCons prime_10664371 (primeCons prime_10775953 (primeCons prime_10970159 (primeCons prime_10988711 (primeCons prime_11632679 (primeCons prime_11698009 (primeCons prime_11794093 (primeCons prime_11845577 (primeCons prime_12346511 (primeCons prime_12359069 (primeCons prime_12583609 (primeCons prime_12622073 (primeCons prime_13318223 (primeCons prime_13959247 (primeCons prime_14115749 (primeCons prime_14338553 (primeCons prime_14493821 (primeCons prime_14525783 (primeCons prime_14528603 (primeCons prime_14695451 (primeCons prime_14934607 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
