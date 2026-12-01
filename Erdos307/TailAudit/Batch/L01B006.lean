import Erdos307.TailAudit.Batch.Core
import Erdos307.TailAudit.Batch.L00B000
import Erdos307.TailAudit.Batch.L00B001
import Erdos307.TailAudit.Batch.L00B002
import Erdos307.TailAudit.Batch.L00B003
import Erdos307.TailAudit.Batch.L00B005
import Erdos307.TailAudit.Batch.L00B007
import Erdos307.TailAudit.Batch.L00B008
import Erdos307.TailAudit.Batch.L00B009
import Erdos307.TailAudit.Batch.L00B011
import Erdos307.TailAudit.Batch.L00B012
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B014
import Erdos307.TailAudit.Batch.L00B015
import Erdos307.TailAudit.Batch.L00B016
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B018
import Erdos307.TailAudit.Batch.L00B019
import Erdos307.TailAudit.Batch.L00B021
import Erdos307.TailAudit.Batch.L00B022
import Erdos307.TailAudit.Batch.L00B023
import Erdos307.TailAudit.Batch.L00B024
import Erdos307.TailAudit.Batch.L00B025
import Erdos307.TailAudit.Batch.L00B027
import Erdos307.TailAudit.Batch.L00B028
import Erdos307.TailAudit.Batch.L00B029
import Erdos307.TailAudit.Batch.L00B030
import Erdos307.TailAudit.Batch.L00B031
import Erdos307.TailAudit.Batch.L00B032
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_5816339 : Nat.Prime 5816339 := fastPratt 5816339 2 23 [2, 11, 59, 4481]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_59 (primeCons prime_4481 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5920429 : Nat.Prime 5920429 := fastPratt 5920429 13 23 [2, 2, 3, 493369]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_493369 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5931503 : Nat.Prime 5931503 := fastPratt 5931503 5 23 [2, 239, 12409]
  (primeCons prime_2 (primeCons prime_239 (primeCons prime_12409 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_5951063 : Nat.Prime 5951063 := fastPratt 5951063 5 23 [2, 13, 228887]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_228887 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_5987803 : Nat.Prime 5987803 := fastPratt 5987803 3 23 [2, 3, 103, 9689]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_103 (primeCons prime_9689 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6028793 : Nat.Prime 6028793 := fastPratt 6028793 3 23 [2, 2, 2, 7, 11, 9787]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_11 (primeCons prime_9787 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6277169 : Nat.Prime 6277169 := fastPratt 6277169 3 23 [2, 2, 2, 2, 367, 1069]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_367 (primeCons prime_1069 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6295741 : Nat.Prime 6295741 := fastPratt 6295741 2 23 [2, 2, 3, 5, 11, 9539]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_11 (primeCons prime_9539 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6387499 : Nat.Prime 6387499 := fastPratt 6387499 2 23 [2, 3, 3, 3, 3, 3, 3, 13, 337]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_337 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6435449 : Nat.Prime 6435449 := fastPratt 6435449 3 23 [2, 2, 2, 29, 27739]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_29 (primeCons prime_27739 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6468971 : Nat.Prime 6468971 := fastPratt 6468971 2 23 [2, 5, 646897]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_646897 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_6574483 : Nat.Prime 6574483 := fastPratt 6574483 2 23 [2, 3, 3, 365249]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_365249 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6592609 : Nat.Prime 6592609 := fastPratt 6592609 29 23 [2, 2, 2, 2, 2, 3, 3, 11, 2081]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_11 (primeCons prime_2081 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6602993 : Nat.Prime 6602993 := fastPratt 6602993 3 23 [2, 2, 2, 2, 11, 37517]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_37517 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6659111 : Nat.Prime 6659111 := fastPratt 6659111 7 23 [2, 5, 31, 21481]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_31 (primeCons prime_21481 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6676711 : Nat.Prime 6676711 := fastPratt 6676711 6 23 [2, 3, 5, 222557]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_222557 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6685477 : Nat.Prime 6685477 := fastPratt 6685477 5 23 [2, 2, 3, 7, 79589]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_79589 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6752381 : Nat.Prime 6752381 := fastPratt 6752381 2 23 [2, 2, 5, 283, 1193]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_283 (primeCons prime_1193 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6752957 : Nat.Prime 6752957 := fastPratt 6752957 2 23 [2, 2, 7, 241177]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_241177 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6772463 : Nat.Prime 6772463 := fastPratt 6772463 5 23 [2, 41, 82591]
  (primeCons prime_2 (primeCons prime_41 (primeCons prime_82591 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_6778943 : Nat.Prime 6778943 := fastPratt 6778943 5 23 [2, 83, 97, 421]
  (primeCons prime_2 (primeCons prime_83 (primeCons prime_97 (primeCons prime_421 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6844543 : Nat.Prime 6844543 := fastPratt 6844543 3 23 [2, 3, 71, 16067]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_71 (primeCons prime_16067 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6849659 : Nat.Prime 6849659 := fastPratt 6849659 2 23 [2, 83, 41263]
  (primeCons prime_2 (primeCons prime_83 (primeCons prime_41263 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_6873961 : Nat.Prime 6873961 := fastPratt 6873961 7 23 [2, 2, 2, 3, 5, 57283]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_57283 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6910781 : Nat.Prime 6910781 := fastPratt 6910781 2 23 [2, 2, 5, 233, 1483]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_233 (primeCons prime_1483 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7007809 : Nat.Prime 7007809 := fastPratt 7007809 11 23 [2, 2, 2, 2, 2, 2, 3, 17, 19, 113]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_19 (primeCons prime_113 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7038617 : Nat.Prime 7038617 := fastPratt 7038617 5 23 [2, 2, 2, 13, 67679]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_13 (primeCons prime_67679 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7134817 : Nat.Prime 7134817 := fastPratt 7134817 11 23 [2, 2, 2, 2, 2, 3, 13, 5717]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_5717 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7135237 : Nat.Prime 7135237 := fastPratt 7135237 2 23 [2, 2, 3, 3, 3, 66067]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_66067 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7135391 : Nat.Prime 7135391 := fastPratt 7135391 7 23 [2, 5, 53, 13463]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_53 (primeCons prime_13463 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7159843 : Nat.Prime 7159843 := fastPratt 7159843 2 23 [2, 3, 3, 311, 1279]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_311 (primeCons prime_1279 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7207301 : Nat.Prime 7207301 := fastPratt 7207301 2 23 [2, 2, 5, 5, 72073]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_72073 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7231247 : Nat.Prime 7231247 := fastPratt 7231247 5 23 [2, 11, 23, 31, 461]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_23 (primeCons prime_31 (primeCons prime_461 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7262891 : Nat.Prime 7262891 := fastPratt 7262891 2 23 [2, 5, 726289]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_726289 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_7281947 : Nat.Prime 7281947 := fastPratt 7281947 2 23 [2, 7, 113, 4603]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_113 (primeCons prime_4603 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7301137 : Nat.Prime 7301137 := fastPratt 7301137 11 23 [2, 2, 2, 2, 3, 37, 4111]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_37 (primeCons prime_4111 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7335667 : Nat.Prime 7335667 := fastPratt 7335667 3 23 [2, 3, 3, 13, 23, 29, 47]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_23 (primeCons prime_29 (primeCons prime_47 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7400069 : Nat.Prime 7400069 := fastPratt 7400069 2 23 [2, 2, 13, 101, 1409]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_13 (primeCons prime_101 (primeCons prime_1409 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7565923 : Nat.Prime 7565923 := fastPratt 7565923 2 23 [2, 3, 3, 7, 13, 31, 149]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_13 (primeCons prime_31 (primeCons prime_149 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7604447 : Nat.Prime 7604447 := fastPratt 7604447 5 23 [2, 19, 200117]
  (primeCons prime_2 (primeCons prime_19 (primeCons prime_200117 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_7770179 : Nat.Prime 7770179 := fastPratt 7770179 2 23 [2, 13, 298853]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_298853 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_7962943 : Nat.Prime 7962943 := fastPratt 7962943 3 23 [2, 3, 13, 13, 7853]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_13 (primeCons prime_7853 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8002243 : Nat.Prime 8002243 := fastPratt 8002243 3 23 [2, 3, 3, 444569]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_444569 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8038783 : Nat.Prime 8038783 := fastPratt 8038783 5 23 [2, 3, 3, 197, 2267]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_197 (primeCons prime_2267 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8065901 : Nat.Prime 8065901 := fastPratt 8065901 2 23 [2, 2, 5, 5, 79, 1021]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_79 (primeCons prime_1021 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8109859 : Nat.Prime 8109859 := fastPratt 8109859 3 23 [2, 3, 89, 15187]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_89 (primeCons prime_15187 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8111531 : Nat.Prime 8111531 := fastPratt 8111531 2 23 [2, 5, 7, 115879]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_7 (primeCons prime_115879 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8111681 : Nat.Prime 8111681 := fastPratt 8111681 3 23 [2, 2, 2, 2, 2, 2, 5, 25349]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_25349 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8204843 : Nat.Prime 8204843 := fastPratt 8204843 2 23 [2, 97, 42293]
  (primeCons prime_2 (primeCons prime_97 (primeCons prime_42293 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_8264899 : Nat.Prime 8264899 := fastPratt 8264899 2 23 [2, 3, 3, 359, 1279]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_359 (primeCons prime_1279 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8339117 : Nat.Prime 8339117 := fastPratt 8339117 2 23 [2, 2, 47, 44357]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_47 (primeCons prime_44357 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8391223 : Nat.Prime 8391223 := fastPratt 8391223 3 24 [2, 3, 3, 3, 7, 79, 281]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_79 (primeCons prime_281 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8454197 : Nat.Prime 8454197 := fastPratt 8454197 2 24 [2, 2, 29, 31, 2351]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_29 (primeCons prime_31 (primeCons prime_2351 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8533297 : Nat.Prime 8533297 := fastPratt 8533297 5 24 [2, 2, 2, 2, 3, 3, 3, 19753]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_19753 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8578039 : Nat.Prime 8578039 := fastPratt 8578039 3 24 [2, 3, 7, 7, 163, 179]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_7 (primeCons prime_163 (primeCons prime_179 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8616499 : Nat.Prime 8616499 := fastPratt 8616499 2 24 [2, 3, 11, 130553]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_11 (primeCons prime_130553 (primeNil))))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
