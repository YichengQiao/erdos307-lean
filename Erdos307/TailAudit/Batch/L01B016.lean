import Erdos307.TailAudit.Batch.Core
import Erdos307.TailAudit.Batch.L00B000
import Erdos307.TailAudit.Batch.L00B001
import Erdos307.TailAudit.Batch.L00B002
import Erdos307.TailAudit.Batch.L00B003
import Erdos307.TailAudit.Batch.L00B004
import Erdos307.TailAudit.Batch.L00B005
import Erdos307.TailAudit.Batch.L00B006
import Erdos307.TailAudit.Batch.L00B007
import Erdos307.TailAudit.Batch.L00B009
import Erdos307.TailAudit.Batch.L00B010
import Erdos307.TailAudit.Batch.L00B011
import Erdos307.TailAudit.Batch.L00B012
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B014
import Erdos307.TailAudit.Batch.L00B015
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B018
import Erdos307.TailAudit.Batch.L00B019
import Erdos307.TailAudit.Batch.L00B020
import Erdos307.TailAudit.Batch.L00B021
import Erdos307.TailAudit.Batch.L00B022
import Erdos307.TailAudit.Batch.L00B023
import Erdos307.TailAudit.Batch.L00B024
import Erdos307.TailAudit.Batch.L00B025
import Erdos307.TailAudit.Batch.L00B026
import Erdos307.TailAudit.Batch.L00B028
import Erdos307.TailAudit.Batch.L00B029
import Erdos307.TailAudit.Batch.L00B031
import Erdos307.TailAudit.Batch.L00B032
import Erdos307.TailAudit.Batch.L00B033
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_1548102271 : Nat.Prime 1548102271 := fastPratt 1548102271 3 31 [2, 3, 5, 11, 13, 360863]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_11 (primeCons prime_13 (primeCons prime_360863 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1558723511 : Nat.Prime 1558723511 := fastPratt 1558723511 7 31 [2, 5, 47, 67, 49499]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_47 (primeCons prime_67 (primeCons prime_49499 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1561872899 : Nat.Prime 1561872899 := fastPratt 1561872899 2 31 [2, 59, 1721, 7691]
  (primeCons prime_2 (primeCons prime_59 (primeCons prime_1721 (primeCons prime_7691 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1566554839 : Nat.Prime 1566554839 := fastPratt 1566554839 3 31 [2, 3, 47, 431, 12889]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_47 (primeCons prime_431 (primeCons prime_12889 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1587187169 : Nat.Prime 1587187169 := fastPratt 1587187169 3 31 [2, 2, 2, 2, 2, 7, 29, 244333]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_29 (primeCons prime_244333 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1616396311 : Nat.Prime 1616396311 := fastPratt 1616396311 3 31 [2, 3, 3, 3, 3, 5, 19, 127, 827]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_19 (primeCons prime_127 (primeCons prime_827 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1677167417 : Nat.Prime 1677167417 := fastPratt 1677167417 3 31 [2, 2, 2, 2621, 79987]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2621 (primeCons prime_79987 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1681112519 : Nat.Prime 1681112519 := fastPratt 1681112519 7 31 [2, 7649, 109891]
  (primeCons prime_2 (primeCons prime_7649 (primeCons prime_109891 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1695222041 : Nat.Prime 1695222041 := fastPratt 1695222041 3 31 [2, 2, 2, 5, 5623, 7537]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5623 (primeCons prime_7537 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1708755637 : Nat.Prime 1708755637 := fastPratt 1708755637 2 31 [2, 2, 3, 7, 7, 401, 7247]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_7 (primeCons prime_401 (primeCons prime_7247 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1744211009 : Nat.Prime 1744211009 := fastPratt 1744211009 3 31 [2, 2, 2, 2, 2, 2, 2927, 9311]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2927 (primeCons prime_9311 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1761774463 : Nat.Prime 1761774463 := fastPratt 1761774463 5 31 [2, 3, 3, 3, 3, 7, 37, 199, 211]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_37 (primeCons prime_199 (primeCons prime_211 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1831575023 : Nat.Prime 1831575023 := fastPratt 1831575023 5 31 [2, 1429, 640859]
  (primeCons prime_2 (primeCons prime_1429 (primeCons prime_640859 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1969161811 : Nat.Prime 1969161811 := fastPratt 1969161811 3 31 [2, 3, 5, 7, 11, 311, 2741]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_11 (primeCons prime_311 (primeCons prime_2741 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1982933297 : Nat.Prime 1982933297 := fastPratt 1982933297 3 31 [2, 2, 2, 2, 127, 367, 2659]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_127 (primeCons prime_367 (primeCons prime_2659 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1988376629 : Nat.Prime 1988376629 := fastPratt 1988376629 2 31 [2, 2, 7, 73, 972787]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_73 (primeCons prime_972787 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2006012521 : Nat.Prime 2006012521 := fastPratt 2006012521 22 31 [2, 2, 2, 3, 3, 3, 5, 229, 8111]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_229 (primeCons prime_8111 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2010021751 : Nat.Prime 2010021751 := fastPratt 2010021751 3 31 [2, 3, 3, 3, 5, 5, 5, 11, 11, 23, 107]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_11 (primeCons prime_11 (primeCons prime_23 (primeCons prime_107 (primeNil)))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2034443381 : Nat.Prime 2034443381 := fastPratt 2034443381 2 31 [2, 2, 5, 17, 23, 29, 8971]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_17 (primeCons prime_23 (primeCons prime_29 (primeCons prime_8971 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2096957801 : Nat.Prime 2096957801 := fastPratt 2096957801 12 31 [2, 2, 2, 5, 5, 7, 19, 31, 2543]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_7 (primeCons prime_19 (primeCons prime_31 (primeCons prime_2543 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2139090221 : Nat.Prime 2139090221 := fastPratt 2139090221 2 31 [2, 2, 5, 1297, 82463]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_1297 (primeCons prime_82463 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2191732789 : Nat.Prime 2191732789 := fastPratt 2191732789 10 32 [2, 2, 3, 7, 107, 243851]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_107 (primeCons prime_243851 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2352664597 : Nat.Prime 2352664597 := fastPratt 2352664597 2 32 [2, 2, 3, 193, 293, 3467]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_193 (primeCons prime_293 (primeCons prime_3467 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2385956813 : Nat.Prime 2385956813 := fastPratt 2385956813 2 32 [2, 2, 863, 691181]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_863 (primeCons prime_691181 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2391487009 : Nat.Prime 2391487009 := fastPratt 2391487009 17 32 [2, 2, 2, 2, 2, 3, 23, 37, 73, 401]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_23 (primeCons prime_37 (primeCons prime_73 (primeCons prime_401 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2567082709 : Nat.Prime 2567082709 := fastPratt 2567082709 2 32 [2, 2, 3, 3, 7283, 9791]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7283 (primeCons prime_9791 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2603433433 : Nat.Prime 2603433433 := fastPratt 2603433433 5 32 [2, 2, 2, 3, 5813, 18661]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5813 (primeCons prime_18661 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2612696167 : Nat.Prime 2612696167 := fastPratt 2612696167 3 32 [2, 3, 3, 9323, 15569]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_9323 (primeCons prime_15569 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2631652963 : Nat.Prime 2631652963 := fastPratt 2631652963 3 32 [2, 3, 23, 491, 38839]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_23 (primeCons prime_491 (primeCons prime_38839 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2663697601 : Nat.Prime 2663697601 := fastPratt 2663697601 7 32 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 97, 1907]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_97 (primeCons prime_1907 (primeNil))))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2676630557 : Nat.Prime 2676630557 := fastPratt 2676630557 2 32 [2, 2, 73, 683, 13421]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_73 (primeCons prime_683 (primeCons prime_13421 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2731819823 : Nat.Prime 2731819823 := fastPratt 2731819823 5 32 [2, 47, 151, 192463]
  (primeCons prime_2 (primeCons prime_47 (primeCons prime_151 (primeCons prime_192463 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2770414343 : Nat.Prime 2770414343 := fastPratt 2770414343 5 32 [2, 47, 569, 51797]
  (primeCons prime_2 (primeCons prime_47 (primeCons prime_569 (primeCons prime_51797 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2788689601 : Nat.Prime 2788689601 := fastPratt 2788689601 23 32 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 64553]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_64553 (primeNil))))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2799454289 : Nat.Prime 2799454289 := fastPratt 2799454289 3 32 [2, 2, 2, 2, 1663, 105211]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_1663 (primeCons prime_105211 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2853505121 : Nat.Prime 2853505121 := fastPratt 2853505121 7 32 [2, 2, 2, 2, 2, 5, 19, 23, 37, 1103]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_19 (primeCons prime_23 (primeCons prime_37 (primeCons prime_1103 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2885141899 : Nat.Prime 2885141899 := fastPratt 2885141899 2 32 [2, 3, 3, 317, 505633]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_317 (primeCons prime_505633 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2954830513 : Nat.Prime 2954830513 := fastPratt 2954830513 5 32 [2, 2, 2, 2, 3, 509, 120941]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_509 (primeCons prime_120941 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2984105209 : Nat.Prime 2984105209 := fastPratt 2984105209 11 32 [2, 2, 2, 3, 7, 89, 109, 1831]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_89 (primeCons prime_109 (primeCons prime_1831 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2989510481 : Nat.Prime 2989510481 := fastPratt 2989510481 3 32 [2, 2, 2, 2, 5, 11, 263, 12917]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_263 (primeCons prime_12917 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3082241131 : Nat.Prime 3082241131 := fastPratt 3082241131 2 32 [2, 3, 5, 2861, 35911]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_2861 (primeCons prime_35911 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3140615029 : Nat.Prime 3140615029 := fastPratt 3140615029 6 32 [2, 2, 3, 8929, 29311]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_8929 (primeCons prime_29311 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3190881433 : Nat.Prime 3190881433 := fastPratt 3190881433 5 32 [2, 2, 2, 3, 19, 67, 71, 1471]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_19 (primeCons prime_67 (primeCons prime_71 (primeCons prime_1471 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3233259119 : Nat.Prime 3233259119 := fastPratt 3233259119 19 32 [2, 59, 557, 49193]
  (primeCons prime_2 (primeCons prime_59 (primeCons prime_557 (primeCons prime_49193 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3257662169 : Nat.Prime 3257662169 := fastPratt 3257662169 3 32 [2, 2, 2, 607, 670853]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_607 (primeCons prime_670853 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3414103663 : Nat.Prime 3414103663 := fastPratt 3414103663 3 32 [2, 3, 127, 463, 9677]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_127 (primeCons prime_463 (primeCons prime_9677 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3475527577 : Nat.Prime 3475527577 := fastPratt 3475527577 5 32 [2, 2, 2, 3, 19, 53, 143807]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_19 (primeCons prime_53 (primeCons prime_143807 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3595228261 : Nat.Prime 3595228261 := fastPratt 3595228261 2 32 [2, 2, 3, 5, 13, 13, 19, 18661]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_13 (primeCons prime_13 (primeCons prime_19 (primeCons prime_18661 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3633991063 : Nat.Prime 3633991063 := fastPratt 3633991063 3 32 [2, 3, 13, 2797, 16657]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_2797 (primeCons prime_16657 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3766633687 : Nat.Prime 3766633687 := fastPratt 3766633687 5 32 [2, 3, 3, 23, 1163, 7823]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_23 (primeCons prime_1163 (primeCons prime_7823 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3800765273 : Nat.Prime 3800765273 := fastPratt 3800765273 3 32 [2, 2, 2, 23, 41, 157, 3209]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_23 (primeCons prime_41 (primeCons prime_157 (primeCons prime_3209 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3807565963 : Nat.Prime 3807565963 := fastPratt 3807565963 3 32 [2, 3, 29, 113, 197, 983]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_29 (primeCons prime_113 (primeCons prime_197 (primeCons prime_983 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3818957039 : Nat.Prime 3818957039 := fastPratt 3818957039 7 32 [2, 13, 881, 166723]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_881 (primeCons prime_166723 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3842747081 : Nat.Prime 3842747081 := fastPratt 3842747081 3 32 [2, 2, 2, 5, 23, 29, 144031]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_23 (primeCons prime_29 (primeCons prime_144031 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3909396389 : Nat.Prime 3909396389 := fastPratt 3909396389 3 32 [2, 2, 23, 29, 53, 27647]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_23 (primeCons prime_29 (primeCons prime_53 (primeCons prime_27647 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3925983641 : Nat.Prime 3925983641 := fastPratt 3925983641 3 32 [2, 2, 2, 5, 7907, 12413]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_7907 (primeCons prime_12413 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
