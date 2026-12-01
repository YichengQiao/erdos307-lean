import Erdos307.TailAudit.Batch.Supported
import Erdos307.TailAudit.Batch2.L00B001
import Erdos307.TailAudit.Batch2.L00B003
import Erdos307.TailAudit.Batch2.L00B004
import Erdos307.TailAudit.Batch2.L00B005
import Erdos307.TailAudit.Batch2.L00B006
import Erdos307.TailAudit.Prime261
namespace TailCertificate.Batch2
open TailCertificate.Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_1151007331231 : Nat.Prime 1151007331231 := fastPratt 1151007331231 14 41 [2, 3, 3, 5, 23, 241, 2307229] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_23 (primeCons prime_241 (primeCons prime_2307229 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1648538170063 : Nat.Prime 1648538170063 := fastPratt 1648538170063 3 41 [2, 3, 7, 39250908811] (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_39250908811 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3059306722369 : Nat.Prime 3059306722369 := fastPratt 3059306722369 11 42 [2, 2, 2, 2, 2, 2, 3, 3, 3, 13, 101, 1348387] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_101 (primeCons prime_1348387 (primeNil))))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3866540618357 : Nat.Prime 3866540618357 := fastPratt 3866540618357 2 42 [2, 2, 13, 67, 14737, 75307] (primeCons prime_2 (primeCons prime_2 (primeCons prime_13 (primeCons prime_67 (primeCons prime_14737 (primeCons prime_75307 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4105380692267 : Nat.Prime 4105380692267 := fastPratt 4105380692267 2 42 [2, 7, 7, 17, 19, 139, 933061] (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_17 (primeCons prime_19 (primeCons prime_139 (primeCons prime_933061 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4253987350553 : Nat.Prime 4253987350553 := fastPratt 4253987350553 3 42 [2, 2, 2, 37, 37, 317, 1225303] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_37 (primeCons prime_37 (primeCons prime_317 (primeCons prime_1225303 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11907165538507 : Nat.Prime 11907165538507 := fastPratt 11907165538507 5 44 [2, 3, 7, 235849, 1202057] (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_235849 (primeCons prime_1202057 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_14132823110641 : Nat.Prime 14132823110641 := fastPratt 14132823110641 23 44 [2, 2, 2, 2, 3, 3, 5, 13, 17, 953, 93199] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_13 (primeCons prime_17 (primeCons prime_953 (primeCons prime_93199 (primeNil)))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_44625908875409 : Nat.Prime 44625908875409 := fastPratt 44625908875409 6 46 [2, 2, 2, 2, 7, 7, 67, 10463, 81197] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_67 (primeCons prime_10463 (primeCons prime_81197 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6508759390723477 : Nat.Prime 6508759390723477 := fastPratt 6508759390723477 2 53 [2, 2, 3, 3, 3, 41, 929, 18691, 84653] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_41 (primeCons prime_929 (primeCons prime_18691 (primeCons prime_84653 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_33619822640684237 : Nat.Prime 33619822640684237 := fastPratt 33619822640684237 2 55 [2, 2, 11, 37, 1477309, 13978793] (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_37 (primeCons prime_1477309 (primeCons prime_13978793 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11653573748376772868051796691785683313084751020618485727168580343 : Nat.Prime 11653573748376772868051796691785683313084751020618485727168580343 := blsCheck 11653573748376772868051796691785683313084751020618485727168580343 7531445788966669119866314285145011677654267120929242642131644478 12408031348445468327102 6448588601169539116639 75692589812926878941 6448588601169539116638 74 [2, 7, 443, 1031, 18121, 154897, 691333] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_7 (primeCons prime_443 (primeCons prime_1031 (primeCons prime_18121 (primeCons prime_154897 (primeCons prime_691333 (primeNil)))))))) (by decide) (by decide +kernel)

end TailCertificate.Batch2
