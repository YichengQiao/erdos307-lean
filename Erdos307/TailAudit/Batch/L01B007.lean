import Erdos307.TailAudit.Batch.Core
import Erdos307.TailAudit.Batch.L00B000
import Erdos307.TailAudit.Batch.L00B001
import Erdos307.TailAudit.Batch.L00B002
import Erdos307.TailAudit.Batch.L00B003
import Erdos307.TailAudit.Batch.L00B004
import Erdos307.TailAudit.Batch.L00B005
import Erdos307.TailAudit.Batch.L00B008
import Erdos307.TailAudit.Batch.L00B009
import Erdos307.TailAudit.Batch.L00B010
import Erdos307.TailAudit.Batch.L00B011
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B014
import Erdos307.TailAudit.Batch.L00B015
import Erdos307.TailAudit.Batch.L00B016
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B019
import Erdos307.TailAudit.Batch.L00B020
import Erdos307.TailAudit.Batch.L00B022
import Erdos307.TailAudit.Batch.L00B024
import Erdos307.TailAudit.Batch.L00B025
import Erdos307.TailAudit.Batch.L00B026
import Erdos307.TailAudit.Batch.L00B027
import Erdos307.TailAudit.Batch.L00B029
import Erdos307.TailAudit.Batch.L00B030
import Erdos307.TailAudit.Batch.L00B031
import Erdos307.TailAudit.Batch.L00B032
import Erdos307.TailAudit.Batch.L00B033
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_8630231 : Nat.Prime 8630231 := fastPratt 8630231 7 24 [2, 5, 7, 123289]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_7 (primeCons prime_123289 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8755319 : Nat.Prime 8755319 := fastPratt 8755319 11 24 [2, 11, 11, 11, 11, 13, 23]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_11 (primeCons prime_11 (primeCons prime_11 (primeCons prime_13 (primeCons prime_23 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8894681 : Nat.Prime 8894681 := fastPratt 8894681 6 24 [2, 2, 2, 5, 222367]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_222367 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8898671 : Nat.Prime 8898671 := fastPratt 8898671 11 24 [2, 5, 11, 80897]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_80897 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8906123 : Nat.Prime 8906123 := fastPratt 8906123 2 24 [2, 37, 61, 1973]
  (primeCons prime_2 (primeCons prime_37 (primeCons prime_61 (primeCons prime_1973 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8938247 : Nat.Prime 8938247 := fastPratt 8938247 5 24 [2, 19, 41, 5737]
  (primeCons prime_2 (primeCons prime_19 (primeCons prime_41 (primeCons prime_5737 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9001429 : Nat.Prime 9001429 := fastPratt 9001429 2 24 [2, 2, 3, 750119]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_750119 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9013639 : Nat.Prime 9013639 := fastPratt 9013639 3 24 [2, 3, 17, 19, 4651]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_19 (primeCons prime_4651 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9205769 : Nat.Prime 9205769 := fastPratt 9205769 6 24 [2, 2, 2, 11, 13, 13, 619]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_13 (primeCons prime_13 (primeCons prime_619 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9255203 : Nat.Prime 9255203 := fastPratt 9255203 2 24 [2, 11, 420691]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_420691 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_9311537 : Nat.Prime 9311537 := fastPratt 9311537 3 24 [2, 2, 2, 2, 13, 89, 503]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_13 (primeCons prime_89 (primeCons prime_503 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9320093 : Nat.Prime 9320093 := fastPratt 9320093 2 24 [2, 2, 1459, 1597]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_1459 (primeCons prime_1597 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9376277 : Nat.Prime 9376277 := fastPratt 9376277 2 24 [2, 2, 7, 13, 25759]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_13 (primeCons prime_25759 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9448097 : Nat.Prime 9448097 := fastPratt 9448097 3 24 [2, 2, 2, 2, 2, 7, 42179]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_42179 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9465661 : Nat.Prime 9465661 := fastPratt 9465661 2 24 [2, 2, 3, 3, 3, 3, 5, 5843]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5843 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9557747 : Nat.Prime 9557747 := fastPratt 9557747 2 24 [2, 11, 193, 2251]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_193 (primeCons prime_2251 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9646541 : Nat.Prime 9646541 := fastPratt 9646541 2 24 [2, 2, 5, 61, 7907]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_61 (primeCons prime_7907 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9765181 : Nat.Prime 9765181 := fastPratt 9765181 2 24 [2, 2, 3, 3, 5, 54251]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_54251 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9807709 : Nat.Prime 9807709 := fastPratt 9807709 6 24 [2, 2, 3, 17, 131, 367]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_131 (primeCons prime_367 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9871259 : Nat.Prime 9871259 := fastPratt 9871259 2 24 [2, 109, 45281]
  (primeCons prime_2 (primeCons prime_109 (primeCons prime_45281 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_9903913 : Nat.Prime 9903913 := fastPratt 9903913 7 24 [2, 2, 2, 3, 412663]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_412663 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9927497 : Nat.Prime 9927497 := fastPratt 9927497 3 24 [2, 2, 2, 43, 28859]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_43 (primeCons prime_28859 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9986467 : Nat.Prime 9986467 := fastPratt 9986467 5 24 [2, 3, 7, 47, 5059]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_47 (primeCons prime_5059 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10038001 : Nat.Prime 10038001 := fastPratt 10038001 11 24 [2, 2, 2, 2, 3, 5, 5, 5, 7, 239]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_7 (primeCons prime_239 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10062851 : Nat.Prime 10062851 := fastPratt 10062851 2 24 [2, 5, 5, 7, 28751]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_7 (primeCons prime_28751 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10197587 : Nat.Prime 10197587 := fastPratt 10197587 2 24 [2, 7, 7, 17, 6121]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_17 (primeCons prime_6121 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10491913 : Nat.Prime 10491913 := fastPratt 10491913 5 24 [2, 2, 2, 3, 3, 145721]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_145721 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10513067 : Nat.Prime 10513067 := fastPratt 10513067 2 24 [2, 863, 6091]
  (primeCons prime_2 (primeCons prime_863 (primeCons prime_6091 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_10547903 : Nat.Prime 10547903 := fastPratt 10547903 5 24 [2, 59, 71, 1259]
  (primeCons prime_2 (primeCons prime_59 (primeCons prime_71 (primeCons prime_1259 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10664371 : Nat.Prime 10664371 := fastPratt 10664371 2 24 [2, 3, 3, 5, 118493]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_118493 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10775953 : Nat.Prime 10775953 := fastPratt 10775953 10 24 [2, 2, 2, 2, 3, 3, 11, 6803]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_11 (primeCons prime_6803 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10970159 : Nat.Prime 10970159 := fastPratt 10970159 7 24 [2, 139, 39461]
  (primeCons prime_2 (primeCons prime_139 (primeCons prime_39461 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_10988711 : Nat.Prime 10988711 := fastPratt 10988711 13 24 [2, 5, 23, 47777]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_23 (primeCons prime_47777 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11126173 : Nat.Prime 11126173 := fastPratt 11126173 5 24 [2, 2, 3, 19, 48799]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_19 (primeCons prime_48799 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11375971 : Nat.Prime 11375971 := fastPratt 11375971 2 24 [2, 3, 5, 379199]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_379199 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11599999 : Nat.Prime 11599999 := fastPratt 11599999 3 24 [2, 3, 109, 17737]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_109 (primeCons prime_17737 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11698009 : Nat.Prime 11698009 := fastPratt 11698009 17 24 [2, 2, 2, 3, 7, 179, 389]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_179 (primeCons prime_389 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11794093 : Nat.Prime 11794093 := fastPratt 11794093 2 24 [2, 2, 3, 982841]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_982841 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11797169 : Nat.Prime 11797169 := fastPratt 11797169 3 24 [2, 2, 2, 2, 59, 12497]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_59 (primeCons prime_12497 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11845577 : Nat.Prime 11845577 := fastPratt 11845577 3 24 [2, 2, 2, 79, 18743]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_79 (primeCons prime_18743 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11954633 : Nat.Prime 11954633 := fastPratt 11954633 3 24 [2, 2, 2, 1009, 1481]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_1009 (primeCons prime_1481 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12004511 : Nat.Prime 12004511 := fastPratt 12004511 17 24 [2, 5, 7, 7, 24499]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_7 (primeCons prime_7 (primeCons prime_24499 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12111371 : Nat.Prime 12111371 := fastPratt 12111371 2 24 [2, 5, 877, 1381]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_877 (primeCons prime_1381 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12221519 : Nat.Prime 12221519 := fastPratt 12221519 7 24 [2, 2467, 2477]
  (primeCons prime_2 (primeCons prime_2467 (primeCons prime_2477 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_12346511 : Nat.Prime 12346511 := fastPratt 12346511 7 24 [2, 5, 11, 112241]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_112241 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12359069 : Nat.Prime 12359069 := fastPratt 12359069 2 24 [2, 2, 17, 181751]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_181751 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12448049 : Nat.Prime 12448049 := fastPratt 12448049 3 24 [2, 2, 2, 2, 101, 7703]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_101 (primeCons prime_7703 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12473491 : Nat.Prime 12473491 := fastPratt 12473491 2 24 [2, 3, 5, 415783]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_415783 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12550229 : Nat.Prime 12550229 := fastPratt 12550229 2 24 [2, 2, 191, 16427]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_191 (primeCons prime_16427 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12583609 : Nat.Prime 12583609 := fastPratt 12583609 17 24 [2, 2, 2, 3, 347, 1511]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_347 (primeCons prime_1511 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_12628919 : Nat.Prime 12628919 := fastPratt 12628919 7 24 [2, 227, 27817]
  (primeCons prime_2 (primeCons prime_227 (primeCons prime_27817 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_12765143 : Nat.Prime 12765143 := fastPratt 12765143 5 24 [2, 13, 490967]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_490967 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_12819341 : Nat.Prime 12819341 := fastPratt 12819341 2 24 [2, 2, 5, 640967]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_640967 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_13248349 : Nat.Prime 13248349 := fastPratt 13248349 2 24 [2, 2, 3, 487, 2267]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_487 (primeCons prime_2267 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_13304989 : Nat.Prime 13304989 := fastPratt 13304989 22 24 [2, 2, 3, 3, 599, 617]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_599 (primeCons prime_617 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_13419713 : Nat.Prime 13419713 := fastPratt 13419713 3 24 [2, 2, 2, 2, 2, 2, 449, 467]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_449 (primeCons prime_467 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
