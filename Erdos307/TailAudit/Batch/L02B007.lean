import Erdos307.TailAudit.Batch.Core
import Erdos307.TailAudit.Batch.L00B000
import Erdos307.TailAudit.Batch.L00B001
import Erdos307.TailAudit.Batch.L00B002
import Erdos307.TailAudit.Batch.L00B003
import Erdos307.TailAudit.Batch.L00B004
import Erdos307.TailAudit.Batch.L00B005
import Erdos307.TailAudit.Batch.L00B006
import Erdos307.TailAudit.Batch.L00B010
import Erdos307.TailAudit.Batch.L00B012
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B014
import Erdos307.TailAudit.Batch.L00B016
import Erdos307.TailAudit.Batch.L00B018
import Erdos307.TailAudit.Batch.L00B019
import Erdos307.TailAudit.Batch.L00B021
import Erdos307.TailAudit.Batch.L00B026
import Erdos307.TailAudit.Batch.L01B000
import Erdos307.TailAudit.Batch.L01B001
import Erdos307.TailAudit.Batch.L01B003
import Erdos307.TailAudit.Batch.L01B004
import Erdos307.TailAudit.Batch.L01B005
import Erdos307.TailAudit.Batch.L01B006
import Erdos307.TailAudit.Batch.L01B007
import Erdos307.TailAudit.Batch.L01B008
import Erdos307.TailAudit.Batch.L01B009
import Erdos307.TailAudit.Batch.L01B010
import Erdos307.TailAudit.Batch.L01B011
import Erdos307.TailAudit.Batch.L01B012
import Erdos307.TailAudit.Batch.L01B014
import Erdos307.TailAudit.Batch.L01B015
import Erdos307.TailAudit.Batch.L01B016
import Erdos307.TailAudit.Batch.L01B017
import Erdos307.TailAudit.Batch.L01B018
import Erdos307.TailAudit.Batch.L01B019
import Erdos307.TailAudit.Batch.L01B020
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_2400547825111 : Nat.Prime 2400547825111 := fastPratt 2400547825111 3 42 [2, 3, 5, 23, 23, 151263253]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_23 (primeCons prime_23 (primeCons prime_151263253 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2623474961039 : Nat.Prime 2623474961039 := fastPratt 2623474961039 7 42 [2, 24611, 53298829]
  (primeCons prime_2 (primeCons prime_24611 (primeCons prime_53298829 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_2708725847551 : Nat.Prime 2708725847551 := fastPratt 2708725847551 15 42 [2, 3, 5, 5, 503, 35900939]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_503 (primeCons prime_35900939 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2794813926211 : Nat.Prime 2794813926211 := fastPratt 2794813926211 2 42 [2, 3, 3, 5, 6571, 4725839]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_6571 (primeCons prime_4725839 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2946494825657 : Nat.Prime 2946494825657 := fastPratt 2946494825657 3 42 [2, 2, 2, 37, 337, 29538203]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_37 (primeCons prime_337 (primeCons prime_29538203 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3113716085719 : Nat.Prime 3113716085719 := fastPratt 3113716085719 3 42 [2, 3, 7, 31, 2391487009]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_31 (primeCons prime_2391487009 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3277597210127 : Nat.Prime 3277597210127 := fastPratt 3277597210127 5 42 [2, 101, 12611, 1286633]
  (primeCons prime_2 (primeCons prime_101 (primeCons prime_12611 (primeCons prime_1286633 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3502632868697 : Nat.Prime 3502632868697 := fastPratt 3502632868697 3 42 [2, 2, 2, 13, 37, 910247627]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_13 (primeCons prime_37 (primeCons prime_910247627 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3726552642341 : Nat.Prime 3726552642341 := fastPratt 3726552642341 3 42 [2, 2, 5, 11, 16938875647]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_16938875647 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3787069467551 : Nat.Prime 3787069467551 := fastPratt 3787069467551 13 42 [2, 5, 5, 75741389351]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_75741389351 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3892114256969 : Nat.Prime 3892114256969 := fastPratt 3892114256969 3 42 [2, 2, 2, 7, 53, 227, 5776913]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_53 (primeCons prime_227 (primeCons prime_5776913 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3947225521471 : Nat.Prime 3947225521471 := fastPratt 3947225521471 3 42 [2, 3, 5, 7, 11, 1708755637]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_11 (primeCons prime_1708755637 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4079681370397 : Nat.Prime 4079681370397 := fastPratt 4079681370397 2 42 [2, 2, 3, 3, 1231, 92058881]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_1231 (primeCons prime_92058881 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4245769446587 : Nat.Prime 4245769446587 := fastPratt 4245769446587 2 42 [2, 41177, 51555109]
  (primeCons prime_2 (primeCons prime_41177 (primeCons prime_51555109 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_4568344979897 : Nat.Prime 4568344979897 := fastPratt 4568344979897 3 43 [2, 2, 2, 17, 401, 83767511]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_401 (primeCons prime_83767511 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4658840944651 : Nat.Prime 4658840944651 := fastPratt 4658840944651 2 43 [2, 3, 3, 5, 5, 461, 22457657]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_461 (primeCons prime_22457657 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4679009240251 : Nat.Prime 4679009240251 := fastPratt 4679009240251 2 43 [2, 3, 5, 5, 5, 1553, 4017179]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_1553 (primeCons prime_4017179 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4715059817387 : Nat.Prime 4715059817387 := fastPratt 4715059817387 2 43 [2, 347, 383, 17738993]
  (primeCons prime_2 (primeCons prime_347 (primeCons prime_383 (primeCons prime_17738993 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4835276155991 : Nat.Prime 4835276155991 := fastPratt 4835276155991 13 43 [2, 5, 7, 69075373657]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_7 (primeCons prime_69075373657 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4965698025779 : Nat.Prime 4965698025779 := fastPratt 4965698025779 2 43 [2, 7, 269, 1318560283]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_269 (primeCons prime_1318560283 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5598679369319 : Nat.Prime 5598679369319 := fastPratt 5598679369319 11 43 [2, 7, 787, 508139351]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_787 (primeCons prime_508139351 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5672151972133 : Nat.Prime 5672151972133 := fastPratt 5672151972133 2 43 [2, 2, 3, 41, 11528764171]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_41 (primeCons prime_11528764171 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5786204426087 : Nat.Prime 5786204426087 := fastPratt 5786204426087 5 43 [2, 7, 7, 23, 2567082709]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_23 (primeCons prime_2567082709 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5931757628987 : Nat.Prime 5931757628987 := fastPratt 5931757628987 5 43 [2, 7, 55717, 7604447]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_55717 (primeCons prime_7604447 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6690383900917 : Nat.Prime 6690383900917 := fastPratt 6690383900917 5 43 [2, 2, 3, 439, 1171, 1084547]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_439 (primeCons prime_1171 (primeCons prime_1084547 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7061976121793 : Nat.Prime 7061976121793 := fastPratt 7061976121793 3 43 [2, 2, 2, 2, 2, 2, 2357, 46815179]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2357 (primeCons prime_46815179 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7330825320307 : Nat.Prime 7330825320307 := fastPratt 7330825320307 2 43 [2, 3, 2213, 552103127]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_2213 (primeCons prime_552103127 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7754462466727 : Nat.Prime 7754462466727 := fastPratt 7754462466727 3 43 [2, 3, 199, 2687, 2417017]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_199 (primeCons prime_2687 (primeCons prime_2417017 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8033225883713 : Nat.Prime 8033225883713 := fastPratt 8033225883713 3 43 [2, 2, 2, 2, 2, 2, 269, 466613957]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_269 (primeCons prime_466613957 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8254310584339 : Nat.Prime 8254310584339 := fastPratt 8254310584339 7 43 [2, 3, 3, 7, 13, 47, 107218333]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_13 (primeCons prime_47 (primeCons prime_107218333 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8554942771751 : Nat.Prime 8554942771751 := fastPratt 8554942771751 23 43 [2, 5, 5, 5, 17, 137, 14692903]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_17 (primeCons prime_137 (primeCons prime_14692903 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8764170508409 : Nat.Prime 8764170508409 := fastPratt 8764170508409 3 43 [2, 2, 2, 7, 29, 5396656717]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_29 (primeCons prime_5396656717 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9080301556687 : Nat.Prime 9080301556687 := fastPratt 9080301556687 3 44 [2, 3, 79, 19156754339]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_79 (primeCons prime_19156754339 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10454683161121 : Nat.Prime 10454683161121 := fastPratt 10454683161121 7 44 [2, 2, 2, 2, 2, 3, 5, 11, 59, 33560231]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_11 (primeCons prime_59 (primeCons prime_33560231 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10985171282887 : Nat.Prime 10985171282887 := fastPratt 10985171282887 7 44 [2, 3, 43, 13613, 3127759]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_43 (primeCons prime_13613 (primeCons prime_3127759 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11227158364207 : Nat.Prime 11227158364207 := fastPratt 11227158364207 3 44 [2, 3, 1871193060701]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_1871193060701 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_11356854980893 : Nat.Prime 11356854980893 := fastPratt 11356854980893 2 44 [2, 2, 3, 33547, 28211303]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_33547 (primeCons prime_28211303 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12095819883019 : Nat.Prime 12095819883019 := fastPratt 12095819883019 2 44 [2, 3, 3, 170167, 3949003]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_170167 (primeCons prime_3949003 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12360458575547 : Nat.Prime 12360458575547 := fastPratt 12360458575547 2 44 [2, 139, 281, 158228047]
  (primeCons prime_2 (primeCons prime_139 (primeCons prime_281 (primeCons prime_158228047 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12377449145653 : Nat.Prime 12377449145653 := fastPratt 12377449145653 2 44 [2, 2, 3, 1031454095471]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_1031454095471 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12423354984739 : Nat.Prime 12423354984739 := fastPratt 12423354984739 3 44 [2, 3, 3, 3, 3, 167, 459205847]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_167 (primeCons prime_459205847 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_14142427826491 : Nat.Prime 14142427826491 := fastPratt 14142427826491 2 44 [2, 3, 3, 5, 9319, 16862119]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_9319 (primeCons prime_16862119 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_14396890770637 : Nat.Prime 14396890770637 := fastPratt 14396890770637 2 44 [2, 2, 3, 11, 42767, 2550269]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_11 (primeCons prime_42767 (primeCons prime_2550269 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_14924025312841 : Nat.Prime 14924025312841 := fastPratt 14924025312841 17 44 [2, 2, 2, 3, 3, 5, 7, 7, 7, 120861883]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_7 (primeCons prime_7 (primeCons prime_120861883 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_16765333894999 : Nat.Prime 16765333894999 := fastPratt 16765333894999 3 44 [2, 3, 3, 13, 13, 5511286619]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_13 (primeCons prime_5511286619 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_20096324262739 : Nat.Prime 20096324262739 := fastPratt 20096324262739 3 45 [2, 3, 3, 263, 4245104407]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_263 (primeCons prime_4245104407 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_26250635191751 : Nat.Prime 26250635191751 := fastPratt 26250635191751 11 45 [2, 5, 5, 5, 67, 179, 8755319]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_67 (primeCons prime_179 (primeCons prime_8755319 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_26776079183713 : Nat.Prime 26776079183713 := fastPratt 26776079183713 5 45 [2, 2, 2, 2, 2, 3, 37, 569, 13248349]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_37 (primeCons prime_569 (primeCons prime_13248349 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_27361592137877 : Nat.Prime 27361592137877 := fastPratt 27361592137877 2 45 [2, 2, 3121, 2191732789]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3121 (primeCons prime_2191732789 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_27928558017223 : Nat.Prime 27928558017223 := fastPratt 27928558017223 3 45 [2, 3, 31, 150153537727]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_31 (primeCons prime_150153537727 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_29675010777179 : Nat.Prime 29675010777179 := fastPratt 29675010777179 2 45 [2, 13, 44839, 25454327]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_44839 (primeCons prime_25454327 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_29717525974891 : Nat.Prime 29717525974891 := fastPratt 29717525974891 2 45 [2, 3, 5, 13, 43, 113, 15681989]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_13 (primeCons prime_43 (primeCons prime_113 (primeCons prime_15681989 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_30581545732987 : Nat.Prime 30581545732987 := fastPratt 30581545732987 5 45 [2, 3, 5096924288831]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5096924288831 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_31242612040553 : Nat.Prime 31242612040553 := fastPratt 31242612040553 3 45 [2, 2, 2, 11, 14387, 24677117]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_14387 (primeCons prime_24677117 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_32784044035213 : Nat.Prime 32784044035213 := fastPratt 32784044035213 2 45 [2, 2, 3, 3, 3, 139, 433, 5043547]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_139 (primeCons prime_433 (primeCons prime_5043547 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_33984151143841 : Nat.Prime 33984151143841 := fastPratt 33984151143841 11 45 [2, 2, 2, 2, 2, 3, 3, 5, 59, 400001779]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_59 (primeCons prime_400001779 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
