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
import Erdos307.TailAudit.Batch.L00B010
import Erdos307.TailAudit.Batch.L00B012
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B014
import Erdos307.TailAudit.Batch.L00B015
import Erdos307.TailAudit.Batch.L00B016
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B018
import Erdos307.TailAudit.Batch.L00B019
import Erdos307.TailAudit.Batch.L00B020
import Erdos307.TailAudit.Batch.L00B021
import Erdos307.TailAudit.Batch.L00B022
import Erdos307.TailAudit.Batch.L00B024
import Erdos307.TailAudit.Batch.L00B025
import Erdos307.TailAudit.Batch.L00B027
import Erdos307.TailAudit.Batch.L00B028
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
theorem prime_4008234469 : Nat.Prime 4008234469 := fastPratt 4008234469 2 32 [2, 2, 3, 7, 167, 285731]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_167 (primeCons prime_285731 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4036640539 : Nat.Prime 4036640539 := fastPratt 4036640539 3 32 [2, 3, 7, 101, 951589]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_101 (primeCons prime_951589 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4152870439 : Nat.Prime 4152870439 := fastPratt 4152870439 3 32 [2, 3, 53, 571, 22871]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_53 (primeCons prime_571 (primeCons prime_22871 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4201050253 : Nat.Prime 4201050253 := fastPratt 4201050253 2 32 [2, 2, 3, 7, 19, 251, 10487]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_19 (primeCons prime_251 (primeCons prime_10487 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4245104407 : Nat.Prime 4245104407 := fastPratt 4245104407 3 32 [2, 3, 3049, 232049]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3049 (primeCons prime_232049 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4260882793 : Nat.Prime 4260882793 := fastPratt 4260882793 7 32 [2, 2, 2, 3, 31, 1621, 3533]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_31 (primeCons prime_1621 (primeCons prime_3533 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4334105683 : Nat.Prime 4334105683 := fastPratt 4334105683 2 33 [2, 3, 3, 71, 173, 19603]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_71 (primeCons prime_173 (primeCons prime_19603 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4547459317 : Nat.Prime 4547459317 := fastPratt 4547459317 2 33 [2, 2, 3, 19, 31, 173, 3719]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_19 (primeCons prime_31 (primeCons prime_173 (primeCons prime_3719 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4554640073 : Nat.Prime 4554640073 := fastPratt 4554640073 3 33 [2, 2, 2, 1601, 355609]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_1601 (primeCons prime_355609 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4574209141 : Nat.Prime 4574209141 := fastPratt 4574209141 10 33 [2, 2, 3, 3, 5, 1759, 14447]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_1759 (primeCons prime_14447 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4582385191 : Nat.Prime 4582385191 := fastPratt 4582385191 21 33 [2, 3, 3, 3, 5, 17, 811, 1231]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_17 (primeCons prime_811 (primeCons prime_1231 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4719773137 : Nat.Prime 4719773137 := fastPratt 4719773137 10 33 [2, 2, 2, 2, 3, 13, 127, 59557]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_127 (primeCons prime_59557 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4754777387 : Nat.Prime 4754777387 := fastPratt 4754777387 2 33 [2, 11299, 210407]
  (primeCons prime_2 (primeCons prime_11299 (primeCons prime_210407 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_4869423539 : Nat.Prime 4869423539 := fastPratt 4869423539 2 33 [2, 7, 151, 547, 4211]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_151 (primeCons prime_547 (primeCons prime_4211 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5092847699 : Nat.Prime 5092847699 := fastPratt 5092847699 2 33 [2, 53, 167, 173, 1663]
  (primeCons prime_2 (primeCons prime_53 (primeCons prime_167 (primeCons prime_173 (primeCons prime_1663 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5095572319 : Nat.Prime 5095572319 := fastPratt 5095572319 3 33 [2, 3, 3, 1423, 198937]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_1423 (primeCons prime_198937 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5282115281 : Nat.Prime 5282115281 := fastPratt 5282115281 3 33 [2, 2, 2, 2, 5, 13, 13, 13, 41, 733]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_13 (primeCons prime_13 (primeCons prime_13 (primeCons prime_41 (primeCons prime_733 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5297456029 : Nat.Prime 5297456029 := fastPratt 5297456029 6 33 [2, 2, 3, 1123, 393103]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_1123 (primeCons prime_393103 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5304110267 : Nat.Prime 5304110267 := fastPratt 5304110267 2 33 [2, 7, 13, 29, 59, 17033]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_13 (primeCons prime_29 (primeCons prime_59 (primeCons prime_17033 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5304868559 : Nat.Prime 5304868559 := fastPratt 5304868559 7 33 [2, 11, 29, 41, 139, 1459]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_29 (primeCons prime_41 (primeCons prime_139 (primeCons prime_1459 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5396656717 : Nat.Prime 5396656717 := fastPratt 5396656717 2 33 [2, 2, 3, 3, 11, 19, 717259]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_11 (primeCons prime_19 (primeCons prime_717259 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5478361541 : Nat.Prime 5478361541 := fastPratt 5478361541 2 33 [2, 2, 5, 31, 151, 163, 359]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_31 (primeCons prime_151 (primeCons prime_163 (primeCons prime_359 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5511286619 : Nat.Prime 5511286619 := fastPratt 5511286619 2 33 [2, 42373, 65033]
  (primeCons prime_2 (primeCons prime_42373 (primeCons prime_65033 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_5642891249 : Nat.Prime 5642891249 := fastPratt 5642891249 3 33 [2, 2, 2, 2, 401, 557, 1579]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_401 (primeCons prime_557 (primeCons prime_1579 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5663586377 : Nat.Prime 5663586377 := fastPratt 5663586377 3 33 [2, 2, 2, 7, 457, 221303]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_457 (primeCons prime_221303 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5859401539 : Nat.Prime 5859401539 := fastPratt 5859401539 10 33 [2, 3, 53, 2677, 6883]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_53 (primeCons prime_2677 (primeCons prime_6883 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5891289601 : Nat.Prime 5891289601 := fastPratt 5891289601 11 33 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 7, 31, 101]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_7 (primeCons prime_7 (primeCons prime_31 (primeCons prime_101 (primeNil))))))))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5948706107 : Nat.Prime 5948706107 := fastPratt 5948706107 2 33 [2, 7, 4073, 104323]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_4073 (primeCons prime_104323 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6033030169 : Nat.Prime 6033030169 := fastPratt 6033030169 7 33 [2, 2, 2, 3, 11, 47, 486221]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_11 (primeCons prime_47 (primeCons prime_486221 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6096148921 : Nat.Prime 6096148921 := fastPratt 6096148921 26 33 [2, 2, 2, 3, 3, 5, 367, 46141]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_367 (primeCons prime_46141 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6448008601 : Nat.Prime 6448008601 := fastPratt 6448008601 7 33 [2, 2, 2, 3, 3, 5, 5, 11, 23, 14159]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_11 (primeCons prime_23 (primeCons prime_14159 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6579477721 : Nat.Prime 6579477721 := fastPratt 6579477721 7 33 [2, 2, 2, 3, 3, 3, 3, 3, 5, 67, 10103]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_67 (primeCons prime_10103 (primeNil)))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6775953841 : Nat.Prime 6775953841 := fastPratt 6775953841 7 33 [2, 2, 2, 2, 3, 3, 5, 17, 553591]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_17 (primeCons prime_553591 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7121257541 : Nat.Prime 7121257541 := fastPratt 7121257541 2 33 [2, 2, 5, 37, 877, 10973]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_37 (primeCons prime_877 (primeCons prime_10973 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7137464387 : Nat.Prime 7137464387 := fastPratt 7137464387 2 33 [2, 13, 4327, 63443]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_4327 (primeCons prime_63443 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7142467271 : Nat.Prime 7142467271 := fastPratt 7142467271 7 33 [2, 5, 19, 31, 43, 28201]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_19 (primeCons prime_31 (primeCons prime_43 (primeCons prime_28201 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7147166149 : Nat.Prime 7147166149 := fastPratt 7147166149 2 33 [2, 2, 3, 3, 541, 366973]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_541 (primeCons prime_366973 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7202610203 : Nat.Prime 7202610203 := fastPratt 7202610203 2 33 [2, 859, 1051, 3989]
  (primeCons prime_2 (primeCons prime_859 (primeCons prime_1051 (primeCons prime_3989 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7277372437 : Nat.Prime 7277372437 := fastPratt 7277372437 2 33 [2, 2, 3, 673, 901111]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_673 (primeCons prime_901111 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7406536441 : Nat.Prime 7406536441 := fastPratt 7406536441 14 33 [2, 2, 2, 3, 5, 67, 569, 1619]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_67 (primeCons prime_569 (primeCons prime_1619 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7502387897 : Nat.Prime 7502387897 := fastPratt 7502387897 3 33 [2, 2, 2, 2297, 408271]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2297 (primeCons prime_408271 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7588963901 : Nat.Prime 7588963901 := fastPratt 7588963901 10 33 [2, 2, 5, 5, 7, 83, 130619]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_7 (primeCons prime_83 (primeCons prime_130619 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7716520561 : Nat.Prime 7716520561 := fastPratt 7716520561 11 33 [2, 2, 2, 2, 3, 5, 7, 431, 10657]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_431 (primeCons prime_10657 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7840414427 : Nat.Prime 7840414427 := fastPratt 7840414427 2 33 [2, 13, 163, 197, 9391]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_163 (primeCons prime_197 (primeCons prime_9391 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8278291669 : Nat.Prime 8278291669 := fastPratt 8278291669 2 33 [2, 2, 3, 17191, 40129]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_17191 (primeCons prime_40129 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8319641123 : Nat.Prime 8319641123 := fastPratt 8319641123 2 33 [2, 13, 809, 395533]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_809 (primeCons prime_395533 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8804486809 : Nat.Prime 8804486809 := fastPratt 8804486809 11 34 [2, 2, 2, 3, 3, 3, 3, 3, 13, 348389]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_348389 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8960044393 : Nat.Prime 8960044393 := fastPratt 8960044393 7 34 [2, 2, 2, 3, 3, 3, 3, 13, 29, 36677]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_29 (primeCons prime_36677 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9302308699 : Nat.Prime 9302308699 := fastPratt 9302308699 2 34 [2, 3, 41, 149, 253787]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_41 (primeCons prime_149 (primeCons prime_253787 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_9977643089 : Nat.Prime 9977643089 := fastPratt 9977643089 3 34 [2, 2, 2, 2, 7, 211, 422209]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_211 (primeCons prime_422209 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10110181771 : Nat.Prime 10110181771 := fastPratt 10110181771 2 34 [2, 3, 3, 5, 13, 19, 454799]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_13 (primeCons prime_19 (primeCons prime_454799 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10144539529 : Nat.Prime 10144539529 := fastPratt 10144539529 7 34 [2, 2, 2, 3, 23, 37, 127, 3911]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_23 (primeCons prime_37 (primeCons prime_127 (primeCons prime_3911 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10386412271 : Nat.Prime 10386412271 := fastPratt 10386412271 11 34 [2, 5, 13, 4349, 18371]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_13 (primeCons prime_4349 (primeCons prime_18371 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10587206753 : Nat.Prime 10587206753 := fastPratt 10587206753 3 34 [2, 2, 2, 2, 2, 19, 151, 115319]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_19 (primeCons prime_151 (primeCons prime_115319 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10918439383 : Nat.Prime 10918439383 := fastPratt 10918439383 5 34 [2, 3, 31, 827, 70981]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_31 (primeCons prime_827 (primeCons prime_70981 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11277948137 : Nat.Prime 11277948137 := fastPratt 11277948137 3 34 [2, 2, 2, 7, 13, 419, 36973]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_13 (primeCons prime_419 (primeCons prime_36973 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
