import Erdos307.TailAudit.Batch.Core
import Erdos307.TailAudit.Batch.L00B000
import Erdos307.TailAudit.Batch.L00B001
import Erdos307.TailAudit.Batch.L00B002
import Erdos307.TailAudit.Batch.L00B003
import Erdos307.TailAudit.Batch.L00B004
import Erdos307.TailAudit.Batch.L00B005
import Erdos307.TailAudit.Batch.L00B006
import Erdos307.TailAudit.Batch.L00B007
import Erdos307.TailAudit.Batch.L00B008
import Erdos307.TailAudit.Batch.L00B009
import Erdos307.TailAudit.Batch.L00B010
import Erdos307.TailAudit.Batch.L00B011
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B016
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B018
import Erdos307.TailAudit.Batch.L00B019
import Erdos307.TailAudit.Batch.L00B021
import Erdos307.TailAudit.Batch.L00B022
import Erdos307.TailAudit.Batch.L00B023
import Erdos307.TailAudit.Batch.L00B024
import Erdos307.TailAudit.Batch.L00B026
import Erdos307.TailAudit.Batch.L00B029
import Erdos307.TailAudit.Batch.L00B031
import Erdos307.TailAudit.Batch.L00B032
import Erdos307.TailAudit.Batch.L00B033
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
import Erdos307.TailAudit.Batch.L01B013
import Erdos307.TailAudit.Batch.L01B014
import Erdos307.TailAudit.Batch.L01B015
import Erdos307.TailAudit.Batch.L01B016
import Erdos307.TailAudit.Batch.L01B017
import Erdos307.TailAudit.Batch.L01B018
import Erdos307.TailAudit.Batch.L01B019
import Erdos307.TailAudit.Batch.L01B020
import Erdos307.TailAudit.Batch.L01B021
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_3068134467590887 : Nat.Prime 3068134467590887 := fastPratt 3068134467590887 3 52 [2, 3, 31, 3011, 5478361541]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_31 (primeCons prime_3011 (primeCons prime_5478361541 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3262727674785191 : Nat.Prime 3262727674785191 := fastPratt 3262727674785191 7 52 [2, 5, 2789, 116985574571]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_2789 (primeCons prime_116985574571 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3379643424086261 : Nat.Prime 3379643424086261 := fastPratt 3379643424086261 2 52 [2, 2, 5, 281, 3041, 197750753]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_281 (primeCons prime_3041 (primeCons prime_197750753 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4142561983103693 : Nat.Prime 4142561983103693 := fastPratt 4142561983103693 2 52 [2, 2, 34961, 29622736643]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_34961 (primeCons prime_29622736643 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5113980039293989 : Nat.Prime 5113980039293989 := fastPratt 5113980039293989 6 53 [2, 2, 3, 557, 765107725807]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_557 (primeCons prime_765107725807 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5663891639247857 : Nat.Prime 5663891639247857 := fastPratt 5663891639247857 3 53 [2, 2, 2, 2, 7, 6949, 7277372437]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_6949 (primeCons prime_7277372437 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5790393225633017 : Nat.Prime 5790393225633017 := fastPratt 5790393225633017 6 53 [2, 2, 2, 7, 11, 13, 1609, 449394703]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_11 (primeCons prime_13 (primeCons prime_1609 (primeCons prime_449394703 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5920830442291081 : Nat.Prime 5920830442291081 := fastPratt 5920830442291081 29 53 [2, 2, 2, 3, 5, 109, 109, 4152870439]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_109 (primeCons prime_109 (primeCons prime_4152870439 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6570337129288903 : Nat.Prime 6570337129288903 := fastPratt 6570337129288903 3 53 [2, 3, 3, 97, 1276603, 2947729]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_97 (primeCons prime_1276603 (primeCons prime_2947729 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6601541280008309 : Nat.Prime 6601541280008309 := fastPratt 6601541280008309 2 53 [2, 2, 43633, 37824245869]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_43633 (primeCons prime_37824245869 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6729212887659149 : Nat.Prime 6729212887659149 := fastPratt 6729212887659149 3 53 [2, 2, 17, 67, 590137, 2502809]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_67 (primeCons prime_590137 (primeCons prime_2502809 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8479514094195541 : Nat.Prime 8479514094195541 := fastPratt 8479514094195541 2 53 [2, 2, 3, 5, 11, 4703, 2731819823]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_11 (primeCons prime_4703 (primeCons prime_2731819823 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10647255215197841 : Nat.Prime 10647255215197841 := fastPratt 10647255215197841 3 54 [2, 2, 2, 2, 5, 5387, 24705901279]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5387 (primeCons prime_24705901279 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_13086724657675967 : Nat.Prime 13086724657675967 := fastPratt 13086724657675967 5 54 [2, 11, 710051, 837758303]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_710051 (primeCons prime_837758303 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_15756043155771491 : Nat.Prime 15756043155771491 := fastPratt 15756043155771491 6 54 [2, 5, 11, 13, 31, 67, 5304868559]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_13 (primeCons prime_31 (primeCons prime_67 (primeCons prime_5304868559 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_16890555592843607 : Nat.Prime 16890555592843607 := fastPratt 16890555592843607 5 54 [2, 919, 193441, 47506157]
  (primeCons prime_2 (primeCons prime_919 (primeCons prime_193441 (primeCons prime_47506157 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_43642312194254167 : Nat.Prime 43642312194254167 := fastPratt 43642312194254167 3 56 [2, 3, 3, 59, 332947, 123426419]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_59 (primeCons prime_332947 (primeCons prime_123426419 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_47300079902578991 : Nat.Prime 47300079902578991 := fastPratt 47300079902578991 11 56 [2, 5, 630467, 7502387897]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_630467 (primeCons prime_7502387897 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_53882870433607961 : Nat.Prime 53882870433607961 := fastPratt 53882870433607961 3 56 [2, 2, 2, 5, 89899, 14984279701]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_89899 (primeCons prime_14984279701 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_63583611080254099 : Nat.Prime 63583611080254099 := fastPratt 63583611080254099 2 56 [2, 3, 29983, 353442567901]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_29983 (primeCons prime_353442567901 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_74939715170125549 : Nat.Prime 74939715170125549 := fastPratt 74939715170125549 6 57 [2, 2, 3, 733, 953179, 8938247]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_733 (primeCons prime_953179 (primeCons prime_8938247 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_88678839165901091 : Nat.Prime 88678839165901091 := fastPratt 88678839165901091 6 57 [2, 5, 19, 41, 179, 313, 203181973]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_19 (primeCons prime_41 (primeCons prime_179 (primeCons prime_313 (primeCons prime_203181973 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_97890914758666123 : Nat.Prime 97890914758666123 := fastPratt 97890914758666123 5 57 [2, 3, 3, 89, 281, 217457081581]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_89 (primeCons prime_281 (primeCons prime_217457081581 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_99305446403621201 : Nat.Prime 99305446403621201 := fastPratt 99305446403621201 3 57 [2, 2, 2, 2, 5, 5, 32173, 7716520561]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_32173 (primeCons prime_7716520561 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_110484010460243621 : Nat.Prime 110484010460243621 := fastPratt 110484010460243621 2 57 [2, 2, 5, 17, 4015493, 80924801]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_17 (primeCons prime_4015493 (primeCons prime_80924801 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_166530005669449363 : Nat.Prime 166530005669449363 := fastPratt 166530005669449363 2 58 [2, 3, 23, 59, 20453206296911]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_23 (primeCons prime_59 (primeCons prime_20453206296911 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_167712687535272599 : Nat.Prime 167712687535272599 := fastPratt 167712687535272599 11 58 [2, 7823, 10719205390213]
  (primeCons prime_2 (primeCons prime_7823 (primeCons prime_10719205390213 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_170785679159222921 : Nat.Prime 170785679159222921 := fastPratt 170785679159222921 3 58 [2, 2, 2, 5, 13, 17, 107, 109, 593, 2793407]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_13 (primeCons prime_17 (primeCons prime_107 (primeCons prime_109 (primeCons prime_593 (primeCons prime_2793407 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_220199176604292773 : Nat.Prime 220199176604292773 := fastPratt 220199176604292773 2 58 [2, 2, 100384289, 548390537]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_100384289 (primeCons prime_548390537 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_288558149782129531 : Nat.Prime 288558149782129531 := fastPratt 288558149782129531 2 59 [2, 3, 5, 157, 547, 2591, 43227259]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_157 (primeCons prime_547 (primeCons prime_2591 (primeCons prime_43227259 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_350474224675007023 : Nat.Prime 350474224675007023 := fastPratt 350474224675007023 3 59 [2, 3, 61, 722983, 1324484599]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_61 (primeCons prime_722983 (primeCons prime_1324484599 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_354545532312227089 : Nat.Prime 354545532312227089 := fastPratt 354545532312227089 13 59 [2, 2, 2, 2, 3, 7, 17, 5078771, 12221519]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_17 (primeCons prime_5078771 (primeCons prime_12221519 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_427227723427876499 : Nat.Prime 427227723427876499 := fastPratt 427227723427876499 2 59 [2, 67, 3188266592745347]
  (primeCons prime_2 (primeCons prime_67 (primeCons prime_3188266592745347 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_955176846043767817 : Nat.Prime 955176846043767817 := fastPratt 955176846043767817 10 60 [2, 2, 2, 3, 7, 7, 643, 2213, 570800149]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_7 (primeCons prime_643 (primeCons prime_2213 (primeCons prime_570800149 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_959795596451121511 : Nat.Prime 959795596451121511 := fastPratt 959795596451121511 6 60 [2, 3, 5, 22073, 492047, 2945707]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_22073 (primeCons prime_492047 (primeCons prime_2945707 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1470622397660623937 : Nat.Prime 1470622397660623937 := fastPratt 1470622397660623937 3 61 [2, 2, 2, 2, 2, 2, 71, 487, 105557, 6295741]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_71 (primeCons prime_487 (primeCons prime_105557 (primeCons prime_6295741 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1474735358790408431 : Nat.Prime 1474735358790408431 := fastPratt 1474735358790408431 19 61 [2, 5, 647, 81421, 2799454289]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_647 (primeCons prime_81421 (primeCons prime_2799454289 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1756834614063954611 : Nat.Prime 1756834614063954611 := fastPratt 1756834614063954611 2 61 [2, 5, 17, 79, 21683, 6033030169]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_17 (primeCons prime_79 (primeCons prime_21683 (primeCons prime_6033030169 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1917596560802971603 : Nat.Prime 1917596560802971603 := fastPratt 1917596560802971603 2 61 [2, 3, 41, 577, 13509719186731]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_41 (primeCons prime_577 (primeCons prime_13509719186731 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2910672777299989211 : Nat.Prime 2910672777299989211 := fastPratt 2910672777299989211 2 62 [2, 5, 14410771, 20197897651]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_14410771 (primeCons prime_20197897651 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10808782649136743851 : Nat.Prime 10808782649136743851 := fastPratt 10808782649136743851 2 64 [2, 3, 3, 5, 5, 163, 147358999988231]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_163 (primeCons prime_147358999988231 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_15494621658197977751 : Nat.Prime 15494621658197977751 := fastPratt 15494621658197977751 7 64 [2, 5, 5, 5, 7, 13, 1092733, 623283337]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_7 (primeCons prime_13 (primeCons prime_1092733 (primeCons prime_623283337 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_20226601186264968763 : Nat.Prime 20226601186264968763 := fastPratt 20226601186264968763 2 65 [2, 3, 1412892379, 2385956813]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_1412892379 (primeCons prime_2385956813 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_28521715304225421209 : Nat.Prime 28521715304225421209 := fastPratt 28521715304225421209 3 65 [2, 2, 2, 7, 53, 1567, 59567, 102952529]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_53 (primeCons prime_1567 (primeCons prime_59567 (primeCons prime_102952529 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_29222446205039716019 : Nat.Prime 29222446205039716019 := fastPratt 29222446205039716019 2 65 [2, 13, 22279, 42797, 1178783911]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_22279 (primeCons prime_42797 (primeCons prime_1178783911 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_38186913996446923187 : Nat.Prime 38186913996446923187 := fastPratt 38186913996446923187 2 66 [2, 47, 392424023, 1035216353]
  (primeCons prime_2 (primeCons prime_47 (primeCons prime_392424023 (primeCons prime_1035216353 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_67888994454732621197 : Nat.Prime 67888994454732621197 := fastPratt 67888994454732621197 2 66 [2, 2, 13, 1811, 3631, 198541515803]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_13 (primeCons prime_1811 (primeCons prime_3631 (primeCons prime_198541515803 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_93426889050393748433 : Nat.Prime 93426889050393748433 := fastPratt 93426889050393748433 3 67 [2, 2, 2, 2, 11, 23, 139, 709, 2473, 94699183]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_23 (primeCons prime_139 (primeCons prime_709 (primeCons prime_2473 (primeCons prime_94699183 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_107149209469214426081 : Nat.Prime 107149209469214426081 := fastPratt 107149209469214426081 3 67 [2, 2, 2, 2, 2, 5, 7, 433, 5737, 38512188829]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_7 (primeCons prime_433 (primeCons prime_5737 (primeCons prime_38512188829 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_110946472994165658637 : Nat.Prime 110946472994165658637 := fastPratt 110946472994165658637 2 67 [2, 2, 3, 29, 89, 367, 11447, 852680837]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_29 (primeCons prime_89 (primeCons prime_367 (primeCons prime_11447 (primeCons prime_852680837 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_125677150633607775221 : Nat.Prime 125677150633607775221 := fastPratt 125677150633607775221 3 67 [2, 2, 5, 389, 4051, 9001, 443020399]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_389 (primeCons prime_4051 (primeCons prime_9001 (primeCons prime_443020399 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_270155443991605337299 : Nat.Prime 270155443991605337299 := fastPratt 270155443991605337299 2 68 [2, 3, 7, 89, 868771, 83189614351]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_89 (primeCons prime_868771 (primeCons prime_83189614351 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_451029073532990412527 : Nat.Prime 451029073532990412527 := fastPratt 451029073532990412527 5 69 [2, 11, 53, 1321, 5519, 53057010439]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_53 (primeCons prime_1321 (primeCons prime_5519 (primeCons prime_53057010439 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_861679990854530094683 : Nat.Prime 861679990854530094683 := fastPratt 861679990854530094683 2 70 [2, 257, 87119, 189583, 101501069]
  (primeCons prime_2 (primeCons prime_257 (primeCons prime_87119 (primeCons prime_189583 (primeCons prime_101501069 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_959149694722087349113 : Nat.Prime 959149694722087349113 := fastPratt 959149694722087349113 5 70 [2, 2, 2, 3, 61, 1471, 1789, 2017, 123428771]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_61 (primeCons prime_1471 (primeCons prime_1789 (primeCons prime_2017 (primeCons prime_123428771 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_971914990533212019467 : Nat.Prime 971914990533212019467 := fastPratt 971914990533212019467 2 70 [2, 664511, 25662619, 28496737]
  (primeCons prime_2 (primeCons prime_664511 (primeCons prime_25662619 (primeCons prime_28496737 (primeNil))))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
