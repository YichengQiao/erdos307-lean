import Erdos307.TailAudit.Batch.Supported
import Erdos307.TailAudit.Prime261
namespace TailCertificate.Batch2
open TailCertificate.Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_752911 : Nat.Prime 752911 := by norm_num

theorem prime_792227 : Nat.Prime 792227 := by norm_num

theorem prime_803399 : Nat.Prime 803399 := by norm_num

theorem prime_810553 : Nat.Prime 810553 := by norm_num

theorem prime_933061 : Nat.Prime 933061 := by norm_num

theorem prime_967321 : Nat.Prime 967321 := by norm_num

theorem prime_1094683 : Nat.Prime 1094683 := fastPratt 1094683 3 21 [2, 3, 37, 4931] (primeCons prime_2 (primeCons prime_3 (primeCons prime_37 (primeCons prime_4931 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1118861 : Nat.Prime 1118861 := fastPratt 1118861 2 21 [2, 2, 5, 43, 1301] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_43 (primeCons prime_1301 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1202057 : Nat.Prime 1202057 := fastPratt 1202057 3 21 [2, 2, 2, 31, 37, 131] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_31 (primeCons prime_37 (primeCons prime_131 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1203571 : Nat.Prime 1203571 := fastPratt 1203571 12 21 [2, 3, 3, 5, 43, 311] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_43 (primeCons prime_311 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1225303 : Nat.Prime 1225303 := fastPratt 1225303 3 21 [2, 3, 13, 23, 683] (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_23 (primeCons prime_683 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1322177 : Nat.Prime 1322177 := fastPratt 1322177 3 21 [2, 2, 2, 2, 2, 2, 73, 283] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_73 (primeCons prime_283 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1348387 : Nat.Prime 1348387 := fastPratt 1348387 3 21 [2, 3, 13, 59, 293] (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_59 (primeCons prime_293 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1393451 : Nat.Prime 1393451 := fastPratt 1393451 2 21 [2, 5, 5, 29, 31, 31] (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_29 (primeCons prime_31 (primeCons prime_31 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1477309 : Nat.Prime 1477309 := fastPratt 1477309 10 21 [2, 2, 3, 7, 43, 409] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_43 (primeCons prime_409 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1538167 : Nat.Prime 1538167 := fastPratt 1538167 3 21 [2, 3, 7, 53, 691] (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_53 (primeCons prime_691 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1911029 : Nat.Prime 1911029 := fastPratt 1911029 2 21 [2, 2, 7, 131, 521] (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_131 (primeCons prime_521 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2032837 : Nat.Prime 2032837 := fastPratt 2032837 5 21 [2, 2, 3, 13, 83, 157] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_83 (primeCons prime_157 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2307229 : Nat.Prime 2307229 := fastPratt 2307229 6 22 [2, 2, 3, 7, 11, 11, 227] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_11 (primeCons prime_11 (primeCons prime_227 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2707651 : Nat.Prime 2707651 := fastPratt 2707651 2 22 [2, 3, 3, 5, 5, 11, 547] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_11 (primeCons prime_547 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3249557 : Nat.Prime 3249557 := fastPratt 3249557 2 22 [2, 2, 223, 3643] (primeCons prime_2 (primeCons prime_2 (primeCons prime_223 (primeCons prime_3643 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3411377 : Nat.Prime 3411377 := fastPratt 3411377 3 22 [2, 2, 2, 2, 101, 2111] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_101 (primeCons prime_2111 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3475949 : Nat.Prime 3475949 := fastPratt 3475949 2 22 [2, 2, 7, 43, 2887] (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_43 (primeCons prime_2887 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3823717 : Nat.Prime 3823717 := fastPratt 3823717 2 22 [2, 2, 3, 13, 127, 193] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_127 (primeCons prime_193 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4024981 : Nat.Prime 4024981 := fastPratt 4024981 2 22 [2, 2, 3, 3, 5, 59, 379] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_59 (primeCons prime_379 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5651141 : Nat.Prime 5651141 := fastPratt 5651141 2 23 [2, 2, 5, 11, 17, 1511] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_17 (primeCons prime_1511 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6610759 : Nat.Prime 6610759 := fastPratt 6610759 6 23 [2, 3, 7, 11, 41, 349] (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_11 (primeCons prime_41 (primeCons prime_349 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6984581 : Nat.Prime 6984581 := fastPratt 6984581 2 23 [2, 2, 5, 179, 1951] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_179 (primeCons prime_1951 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7030091 : Nat.Prime 7030091 := fastPratt 7030091 2 23 [2, 5, 727, 967] (primeCons prime_2 (primeCons prime_5 (primeCons prime_727 (primeCons prime_967 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7616443 : Nat.Prime 7616443 := fastPratt 7616443 2 23 [2, 3, 17, 89, 839] (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_89 (primeCons prime_839 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8291209 : Nat.Prime 8291209 := fastPratt 8291209 7 23 [2, 2, 2, 3, 79, 4373] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_79 (primeCons prime_4373 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11906591 : Nat.Prime 11906591 := fastPratt 11906591 7 24 [2, 5, 61, 131, 149] (primeCons prime_2 (primeCons prime_5 (primeCons prime_61 (primeCons prime_131 (primeCons prime_149 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_13978793 : Nat.Prime 13978793 := fastPratt 13978793 3 24 [2, 2, 2, 331, 5279] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_331 (primeCons prime_5279 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_14148047 : Nat.Prime 14148047 := fastPratt 14148047 7 24 [2, 11, 11, 17, 19, 181] (primeCons prime_2 (primeCons prime_11 (primeCons prime_11 (primeCons prime_17 (primeCons prime_19 (primeCons prime_181 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_21329827 : Nat.Prime 21329827 := fastPratt 21329827 2 25 [2, 3, 7, 263, 1931] (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_263 (primeCons prime_1931 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_24732101 : Nat.Prime 24732101 := fastPratt 24732101 3 25 [2, 2, 5, 5, 109, 2269] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_109 (primeCons prime_2269 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_26035963 : Nat.Prime 26035963 := fastPratt 26035963 2 25 [2, 3, 149, 29123] (primeCons prime_2 (primeCons prime_3 (primeCons prime_149 (primeCons prime_29123 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_36167231 : Nat.Prime 36167231 := fastPratt 36167231 11 26 [2, 5, 11, 197, 1669] (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_197 (primeCons prime_1669 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_41392601 : Nat.Prime 41392601 := fastPratt 41392601 3 26 [2, 2, 2, 5, 5, 67, 3089] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_67 (primeCons prime_3089 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_44326291 : Nat.Prime 44326291 := fastPratt 44326291 2 26 [2, 3, 5, 23, 227, 283] (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_23 (primeCons prime_227 (primeCons prime_283 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

end TailCertificate.Batch2
