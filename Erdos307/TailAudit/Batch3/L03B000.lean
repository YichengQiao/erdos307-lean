import Erdos307.TailAudit.Batch2.Supported
import Erdos307.TailAudit.Batch3.L00B000
import Erdos307.TailAudit.Batch3.L00B001
import Erdos307.TailAudit.Batch3.L01B001
import Erdos307.TailAudit.Batch3.L02B000
import Erdos307.TailAudit.Batch3.L02B001
import Erdos307.TailAudit.Batch3.L02B002
import Erdos307.TailAudit.Batch3.L02B003
import Erdos307.TailAudit.Prime261
namespace TailCertificate.Batch3
open TailCertificate.Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
open TailCertificate.Batch2
theorem prime_43137113 : Nat.Prime 43137113 := fastPratt 43137113 3 26 [2, 2, 2, 5392139] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5392139 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_132688727 : Nat.Prime 132688727 := fastPratt 132688727 5 27 [2, 66344363] (primeCons prime_2 (primeCons prime_66344363 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_223629821 : Nat.Prime 223629821 := fastPratt 223629821 2 28 [2, 2, 5, 11181491] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_11181491 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1042584637 : Nat.Prime 1042584637 := fastPratt 1042584637 5 30 [2, 2, 3, 17, 5110709] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_5110709 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1399889389 : Nat.Prime 1399889389 := fastPratt 1399889389 6 31 [2, 2, 3, 23, 5072063] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_23 (primeCons prime_5072063 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8325509741 : Nat.Prime 8325509741 := fastPratt 8325509741 2 33 [2, 2, 5, 416275487] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_416275487 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12453542737 : Nat.Prime 12453542737 := fastPratt 12453542737 5 34 [2, 2, 2, 2, 3, 259448807] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_259448807 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12866878681 : Nat.Prime 12866878681 := fastPratt 12866878681 7 34 [2, 2, 2, 3, 5, 107223989] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_107223989 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_25151530253 : Nat.Prime 25151530253 := fastPratt 25151530253 2 35 [2, 2, 101, 62256263] (primeCons prime_2 (primeCons prime_2 (primeCons prime_101 (primeCons prime_62256263 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_58476890099 : Nat.Prime 58476890099 := fastPratt 58476890099 2 36 [2, 11, 2658040459] (primeCons prime_2 (primeCons prime_11 (primeCons prime_2658040459 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_83609171021 : Nat.Prime 83609171021 := fastPratt 83609171021 2 37 [2, 2, 5, 193, 21660407] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_193 (primeCons prime_21660407 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_329443875829 : Nat.Prime 329443875829 := fastPratt 329443875829 10 39 [2, 2, 3, 3, 9151218773] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_9151218773 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_371930470187 : Nat.Prime 371930470187 := fastPratt 371930470187 2 39 [2, 11, 16905930463] (primeCons prime_2 (primeCons prime_11 (primeCons prime_16905930463 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_491670969533 : Nat.Prime 491670969533 := fastPratt 491670969533 2 39 [2, 2, 122917742383] (primeCons prime_2 (primeCons prime_2 (primeCons prime_122917742383 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_632000630117 : Nat.Prime 632000630117 := fastPratt 632000630117 2 40 [2, 2, 1637, 96518117] (primeCons prime_2 (primeCons prime_2 (primeCons prime_1637 (primeCons prime_96518117 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_700346048111 : Nat.Prime 700346048111 := fastPratt 700346048111 31 40 [2, 5, 70034604811] (primeCons prime_2 (primeCons prime_5 (primeCons prime_70034604811 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1010662654577 : Nat.Prime 1010662654577 := fastPratt 1010662654577 3 40 [2, 2, 2, 2, 131, 482186381] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_131 (primeCons prime_482186381 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1408236889219 : Nat.Prime 1408236889219 := fastPratt 1408236889219 2 41 [2, 3, 234706148203] (primeCons prime_2 (primeCons prime_3 (primeCons prime_234706148203 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1743207322007 : Nat.Prime 1743207322007 := fastPratt 1743207322007 5 41 [2, 871603661003] (primeCons prime_2 (primeCons prime_871603661003 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_1846824931961 : Nat.Prime 1846824931961 := fastPratt 1846824931961 3 41 [2, 2, 2, 5, 71, 650290469] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_71 (primeCons prime_650290469 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2194918333039 : Nat.Prime 2194918333039 := fastPratt 2194918333039 6 41 [2, 3, 3, 3, 3, 89, 152234591] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_89 (primeCons prime_152234591 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2321396297321 : Nat.Prime 2321396297321 := fastPratt 2321396297321 6 42 [2, 2, 2, 5, 58034907433] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_58034907433 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3026545892309 : Nat.Prime 3026545892309 := fastPratt 3026545892309 2 42 [2, 2, 756636473077] (primeCons prime_2 (primeCons prime_2 (primeCons prime_756636473077 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_3096659109121 : Nat.Prime 3096659109121 := fastPratt 3096659109121 17 42 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 806421643] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_806421643 (primeNil)))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3807266109467 : Nat.Prime 3807266109467 := fastPratt 3807266109467 2 42 [2, 19, 100191213407] (primeCons prime_2 (primeCons prime_19 (primeCons prime_100191213407 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_14094771932629 : Nat.Prime 14094771932629 := fastPratt 14094771932629 6 44 [2, 2, 3, 3, 47, 8330243459] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_47 (primeCons prime_8330243459 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_47924808862783 : Nat.Prime 47924808862783 := fastPratt 47924808862783 3 46 [2, 3, 29, 137, 2010437489] (primeCons prime_2 (primeCons prime_3 (primeCons prime_29 (primeCons prime_137 (primeCons prime_2010437489 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_49294085074343 : Nat.Prime 49294085074343 := fastPratt 49294085074343 5 46 [2, 24647042537171] (primeCons prime_2 (primeCons prime_24647042537171 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_102818795607919 : Nat.Prime 102818795607919 := fastPratt 102818795607919 3 47 [2, 3, 3, 3, 13, 307, 477086387] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_307 (primeCons prime_477086387 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_141453747445343 : Nat.Prime 141453747445343 := fastPratt 141453747445343 5 48 [2, 70726873722671] (primeCons prime_2 (primeCons prime_70726873722671 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_151053925847171 : Nat.Prime 151053925847171 := fastPratt 151053925847171 2 48 [2, 5, 37, 103, 3963629647] (primeCons prime_2 (primeCons prime_5 (primeCons prime_37 (primeCons prime_103 (primeCons prime_3963629647 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_167459456667703 : Nat.Prime 167459456667703 := fastPratt 167459456667703 3 48 [2, 3, 23, 1213474323679] (primeCons prime_2 (primeCons prime_3 (primeCons prime_23 (primeCons prime_1213474323679 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_187018846284971 : Nat.Prime 187018846284971 := fastPratt 187018846284971 10 48 [2, 5, 7, 2671697804071] (primeCons prime_2 (primeCons prime_5 (primeCons prime_7 (primeCons prime_2671697804071 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_253161972709207 : Nat.Prime 253161972709207 := fastPratt 253161972709207 7 48 [2, 3, 11, 3835787465291] (primeCons prime_2 (primeCons prime_3 (primeCons prime_11 (primeCons prime_3835787465291 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_285958334478847 : Nat.Prime 285958334478847 := fastPratt 285958334478847 3 49 [2, 3, 7583, 6285074827] (primeCons prime_2 (primeCons prime_3 (primeCons prime_7583 (primeCons prime_6285074827 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_307051683640397 : Nat.Prime 307051683640397 := fastPratt 307051683640397 2 49 [2, 2, 76762920910099] (primeCons prime_2 (primeCons prime_2 (primeCons prime_76762920910099 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_369764759325161 : Nat.Prime 369764759325161 := fastPratt 369764759325161 13 49 [2, 2, 2, 5, 167, 55354005887] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_167 (primeCons prime_55354005887 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_852905168424943 : Nat.Prime 852905168424943 := fastPratt 852905168424943 3 50 [2, 3, 97, 2903, 504813227] (primeCons prime_2 (primeCons prime_3 (primeCons prime_97 (primeCons prime_2903 (primeCons prime_504813227 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_858172026063523 : Nat.Prime 858172026063523 := fastPratt 858172026063523 5 50 [2, 3, 3376123, 42364769] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3376123 (primeCons prime_42364769 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1516887416063069 : Nat.Prime 1516887416063069 := fastPratt 1516887416063069 2 51 [2, 2, 7, 113, 479420801537] (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_113 (primeCons prime_479420801537 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

end TailCertificate.Batch3
