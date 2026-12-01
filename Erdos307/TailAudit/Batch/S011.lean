import Erdos307.TailAudit.Batch.L01B008
import Erdos307.TailAudit.Batch.L01B009
import Erdos307.TailAudit.Batch.L01B010
import Erdos307.TailAudit.Batch.L01B011
import Erdos307.TailAudit.Batch.L02B000
import Erdos307.TailAudit.Batch.L02B001
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S011 : List Nat := [15123991, 15589811, 16078397, 16097803, 16100341, 16345523, 17009227, 18467893, 18903691, 19276987, 19277911, 19281667, 19282309, 19940971, 20581273, 20605339, 22267057, 22309649, 22593379, 23409109, 24075209, 24386231, 25401161, 26426501, 27205991, 27610223, 27800677, 28571591, 29023789, 30307093, 30338653, 30494081, 31099163, 32306333, 33408041, 33640157, 33984889, 34019543, 37627763, 38400223, 38701777, 39662263, 39886883, 41034473, 41224627, 41862311, 42179647, 43498711, 43749239, 44534927, 44846437, 46039943, 47100503, 47425409, 47777659, 48766303, 51498521, 52064191, 52614251, 55158127, 56175607, 57758143, 57963487, 60000649]
theorem S011_ok : PrimeList S011 := primeCons prime_15123991 (primeCons prime_15589811 (primeCons prime_16078397 (primeCons prime_16097803 (primeCons prime_16100341 (primeCons prime_16345523 (primeCons prime_17009227 (primeCons prime_18467893 (primeCons prime_18903691 (primeCons prime_19276987 (primeCons prime_19277911 (primeCons prime_19281667 (primeCons prime_19282309 (primeCons prime_19940971 (primeCons prime_20581273 (primeCons prime_20605339 (primeCons prime_22267057 (primeCons prime_22309649 (primeCons prime_22593379 (primeCons prime_23409109 (primeCons prime_24075209 (primeCons prime_24386231 (primeCons prime_25401161 (primeCons prime_26426501 (primeCons prime_27205991 (primeCons prime_27610223 (primeCons prime_27800677 (primeCons prime_28571591 (primeCons prime_29023789 (primeCons prime_30307093 (primeCons prime_30338653 (primeCons prime_30494081 (primeCons prime_31099163 (primeCons prime_32306333 (primeCons prime_33408041 (primeCons prime_33640157 (primeCons prime_33984889 (primeCons prime_34019543 (primeCons prime_37627763 (primeCons prime_38400223 (primeCons prime_38701777 (primeCons prime_39662263 (primeCons prime_39886883 (primeCons prime_41034473 (primeCons prime_41224627 (primeCons prime_41862311 (primeCons prime_42179647 (primeCons prime_43498711 (primeCons prime_43749239 (primeCons prime_44534927 (primeCons prime_44846437 (primeCons prime_46039943 (primeCons prime_47100503 (primeCons prime_47425409 (primeCons prime_47777659 (primeCons prime_48766303 (primeCons prime_51498521 (primeCons prime_52064191 (primeCons prime_52614251 (primeCons prime_55158127 (primeCons prime_56175607 (primeCons prime_57758143 (primeCons prime_57963487 (primeCons prime_60000649 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
