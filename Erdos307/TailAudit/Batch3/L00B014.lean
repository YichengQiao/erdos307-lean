import Erdos307.TailAudit.Batch2.Supported
import Erdos307.TailAudit.Prime261
namespace TailCertificate.Batch3
open TailCertificate.Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
open TailCertificate.Batch2
theorem prime_1102301 : Nat.Prime 1102301 := fastPratt 1102301 3 21 [2, 2, 5, 5, 73, 151] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_73 (primeCons prime_151 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1114501 : Nat.Prime 1114501 := fastPratt 1114501 7 21 [2, 2, 3, 5, 5, 5, 743] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_743 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1117681 : Nat.Prime 1117681 := fastPratt 1117681 35 21 [2, 2, 2, 2, 3, 5, 4657] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_4657 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1123651 : Nat.Prime 1123651 := fastPratt 1123651 3 21 [2, 3, 3, 5, 5, 11, 227] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_11 (primeCons prime_227 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1130299 : Nat.Prime 1130299 := fastPratt 1130299 2 21 [2, 3, 13, 43, 337] (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_43 (primeCons prime_337 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1140901 : Nat.Prime 1140901 := fastPratt 1140901 2 21 [2, 2, 3, 5, 5, 3803] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_3803 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1162261 : Nat.Prime 1162261 := fastPratt 1162261 10 21 [2, 2, 3, 3, 5, 11, 587] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_11 (primeCons prime_587 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1188679 : Nat.Prime 1188679 := fastPratt 1188679 6 21 [2, 3, 19, 10427] (primeCons prime_2 (primeCons prime_3 (primeCons prime_19 (primeCons prime_10427 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1192717 : Nat.Prime 1192717 := fastPratt 1192717 2 21 [2, 2, 3, 3, 7, 4733] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_4733 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1223549 : Nat.Prime 1223549 := fastPratt 1223549 2 21 [2, 2, 499, 613] (primeCons prime_2 (primeCons prime_2 (primeCons prime_499 (primeCons prime_613 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1272461 : Nat.Prime 1272461 := fastPratt 1272461 3 21 [2, 2, 5, 7, 61, 149] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_7 (primeCons prime_61 (primeCons prime_149 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1280857 : Nat.Prime 1280857 := fastPratt 1280857 5 21 [2, 2, 2, 3, 83, 643] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_83 (primeCons prime_643 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1288361 : Nat.Prime 1288361 := fastPratt 1288361 3 21 [2, 2, 2, 5, 31, 1039] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_31 (primeCons prime_1039 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1323337 : Nat.Prime 1323337 := fastPratt 1323337 5 21 [2, 2, 2, 3, 7, 7877] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_7877 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1343501 : Nat.Prime 1343501 := fastPratt 1343501 2 21 [2, 2, 5, 5, 5, 2687] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_2687 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1367831 : Nat.Prime 1367831 := fastPratt 1367831 22 21 [2, 5, 43, 3181] (primeCons prime_2 (primeCons prime_5 (primeCons prime_43 (primeCons prime_3181 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1417369 : Nat.Prime 1417369 := fastPratt 1417369 11 21 [2, 2, 2, 3, 73, 809] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_73 (primeCons prime_809 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1422241 : Nat.Prime 1422241 := fastPratt 1422241 11 21 [2, 2, 2, 2, 2, 3, 5, 2963] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_2963 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1473047 : Nat.Prime 1473047 := fastPratt 1473047 5 21 [2, 509, 1447] (primeCons prime_2 (primeCons prime_509 (primeCons prime_1447 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1489867 : Nat.Prime 1489867 := fastPratt 1489867 2 21 [2, 3, 7, 19, 1867] (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_19 (primeCons prime_1867 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1506269 : Nat.Prime 1506269 := fastPratt 1506269 2 21 [2, 2, 17, 17, 1303] (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_17 (primeCons prime_1303 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1514059 : Nat.Prime 1514059 := fastPratt 1514059 7 21 [2, 3, 7, 13, 47, 59] (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_13 (primeCons prime_47 (primeCons prime_59 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1524143 : Nat.Prime 1524143 := fastPratt 1524143 5 21 [2, 19, 19, 2111] (primeCons prime_2 (primeCons prime_19 (primeCons prime_19 (primeCons prime_2111 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1666757 : Nat.Prime 1666757 := fastPratt 1666757 2 21 [2, 2, 7, 13, 19, 241] (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_13 (primeCons prime_19 (primeCons prime_241 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1711961 : Nat.Prime 1711961 := fastPratt 1711961 6 21 [2, 2, 2, 5, 127, 337] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_127 (primeCons prime_337 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1865893 : Nat.Prime 1865893 := fastPratt 1865893 2 21 [2, 2, 3, 7, 97, 229] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_97 (primeCons prime_229 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1878403 : Nat.Prime 1878403 := fastPratt 1878403 5 21 [2, 3, 47, 6661] (primeCons prime_2 (primeCons prime_3 (primeCons prime_47 (primeCons prime_6661 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1894397 : Nat.Prime 1894397 := fastPratt 1894397 3 21 [2, 2, 7, 29, 2333] (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_29 (primeCons prime_2333 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1927573 : Nat.Prime 1927573 := fastPratt 1927573 5 21 [2, 2, 3, 29, 29, 191] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_29 (primeCons prime_29 (primeCons prime_191 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2084447 : Nat.Prime 2084447 := fastPratt 2084447 5 21 [2, 7, 13, 13, 881] (primeCons prime_2 (primeCons prime_7 (primeCons prime_13 (primeCons prime_13 (primeCons prime_881 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2186929 : Nat.Prime 2186929 := fastPratt 2186929 7 22 [2, 2, 2, 2, 3, 3, 15187] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_15187 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2335933 : Nat.Prime 2335933 := fastPratt 2335933 2 22 [2, 2, 3, 3, 3, 43, 503] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_43 (primeCons prime_503 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2369441 : Nat.Prime 2369441 := fastPratt 2369441 3 22 [2, 2, 2, 2, 2, 5, 59, 251] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_59 (primeCons prime_251 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2396987 : Nat.Prime 2396987 := fastPratt 2396987 2 22 [2, 241, 4973] (primeCons prime_2 (primeCons prime_241 (primeCons prime_4973 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_2430691 : Nat.Prime 2430691 := fastPratt 2430691 2 22 [2, 3, 5, 81023] (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_81023 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2435729 : Nat.Prime 2435729 := fastPratt 2435729 3 22 [2, 2, 2, 2, 41, 47, 79] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_41 (primeCons prime_47 (primeCons prime_79 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2638651 : Nat.Prime 2638651 := fastPratt 2638651 3 22 [2, 3, 5, 5, 7, 7, 359] (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_7 (primeCons prime_7 (primeCons prime_359 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2658577 : Nat.Prime 2658577 := fastPratt 2658577 5 22 [2, 2, 2, 2, 3, 97, 571] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_97 (primeCons prime_571 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2767231 : Nat.Prime 2767231 := fastPratt 2767231 3 22 [2, 3, 3, 3, 5, 37, 277] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_37 (primeCons prime_277 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2873281 : Nat.Prime 2873281 := fastPratt 2873281 7 22 [2, 2, 2, 2, 2, 2, 3, 5, 41, 73] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_41 (primeCons prime_73 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

end TailCertificate.Batch3
