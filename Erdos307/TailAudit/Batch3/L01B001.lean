import Erdos307.TailAudit.Batch2.Supported
import Erdos307.TailAudit.Batch3.L00B000
import Erdos307.TailAudit.Batch3.L00B001
import Erdos307.TailAudit.Batch3.L00B002
import Erdos307.TailAudit.Batch3.L00B003
import Erdos307.TailAudit.Batch3.L00B004
import Erdos307.TailAudit.Batch3.L00B005
import Erdos307.TailAudit.Batch3.L00B006
import Erdos307.TailAudit.Batch3.L00B008
import Erdos307.TailAudit.Batch3.L00B009
import Erdos307.TailAudit.Batch3.L00B010
import Erdos307.TailAudit.Batch3.L00B011
import Erdos307.TailAudit.Batch3.L00B012
import Erdos307.TailAudit.Batch3.L00B013
import Erdos307.TailAudit.Batch3.L00B014
import Erdos307.TailAudit.Batch3.L00B015
import Erdos307.TailAudit.Prime261
namespace TailCertificate.Batch3
open TailCertificate.Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
open TailCertificate.Batch2
theorem prime_2791559 : Nat.Prime 2791559 := fastPratt 2791559 7 22 [2, 7, 11, 18127] (primeCons prime_2 (primeCons prime_7 (primeCons prime_11 (primeCons prime_18127 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2821699 : Nat.Prime 2821699 := fastPratt 2821699 3 22 [2, 3, 3, 11, 14251] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_11 (primeCons prime_14251 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2924069 : Nat.Prime 2924069 := fastPratt 2924069 2 22 [2, 2, 7, 17, 6143] (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_17 (primeCons prime_6143 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2932373 : Nat.Prime 2932373 := fastPratt 2932373 2 22 [2, 2, 89, 8237] (primeCons prime_2 (primeCons prime_2 (primeCons prime_89 (primeCons prime_8237 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3002537 : Nat.Prime 3002537 := fastPratt 3002537 3 22 [2, 2, 2, 31, 12107] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_31 (primeCons prime_12107 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3040733 : Nat.Prime 3040733 := fastPratt 3040733 2 22 [2, 2, 760183] (primeCons prime_2 (primeCons prime_2 (primeCons prime_760183 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_3160643 : Nat.Prime 3160643 := fastPratt 3160643 2 22 [2, 167, 9463] (primeCons prime_2 (primeCons prime_167 (primeCons prime_9463 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_3251453 : Nat.Prime 3251453 := fastPratt 3251453 2 22 [2, 2, 479, 1697] (primeCons prime_2 (primeCons prime_2 (primeCons prime_479 (primeCons prime_1697 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3317711 : Nat.Prime 3317711 := fastPratt 3317711 13 22 [2, 5, 11, 30161] (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_30161 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3376123 : Nat.Prime 3376123 := fastPratt 3376123 2 22 [2, 3, 29, 19403] (primeCons prime_2 (primeCons prime_3 (primeCons prime_29 (primeCons prime_19403 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3944599 : Nat.Prime 3944599 := fastPratt 3944599 3 22 [2, 3, 7, 7, 13417] (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_7 (primeCons prime_13417 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4019909 : Nat.Prime 4019909 := fastPratt 4019909 2 22 [2, 2, 1004977] (primeCons prime_2 (primeCons prime_2 (primeCons prime_1004977 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_4134707 : Nat.Prime 4134707 := fastPratt 4134707 2 22 [2, 17, 121609] (primeCons prime_2 (primeCons prime_17 (primeCons prime_121609 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_4200397 : Nat.Prime 4200397 := fastPratt 4200397 6 23 [2, 2, 3, 350033] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_350033 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4301261 : Nat.Prime 4301261 := fastPratt 4301261 7 23 [2, 2, 5, 215063] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_215063 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4464371 : Nat.Prime 4464371 := fastPratt 4464371 6 23 [2, 5, 17, 26261] (primeCons prime_2 (primeCons prime_5 (primeCons prime_17 (primeCons prime_26261 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4476907 : Nat.Prime 4476907 := fastPratt 4476907 2 23 [2, 3, 3, 7, 35531] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_35531 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4677859 : Nat.Prime 4677859 := fastPratt 4677859 7 23 [2, 3, 3, 3, 86627] (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_86627 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4738883 : Nat.Prime 4738883 := fastPratt 4738883 2 23 [2, 2369441] (primeCons prime_2 (primeCons prime_2369441 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_4752733 : Nat.Prime 4752733 := fastPratt 4752733 2 23 [2, 2, 3, 396061] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_396061 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4871459 : Nat.Prime 4871459 := fastPratt 4871459 2 23 [2, 2435729] (primeCons prime_2 (primeCons prime_2435729 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_5266159 : Nat.Prime 5266159 := fastPratt 5266159 3 23 [2, 3, 17, 17, 3037] (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_17 (primeCons prime_3037 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5523631 : Nat.Prime 5523631 := fastPratt 5523631 7 23 [2, 3, 5, 7, 29, 907] (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_29 (primeCons prime_907 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5667773 : Nat.Prime 5667773 := fastPratt 5667773 2 23 [2, 2, 11, 128813] (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_128813 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5669773 : Nat.Prime 5669773 := fastPratt 5669773 2 23 [2, 2, 3, 17, 27793] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_27793 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5721349 : Nat.Prime 5721349 := fastPratt 5721349 2 23 [2, 2, 3, 59, 8081] (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_59 (primeCons prime_8081 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_5785027 : Nat.Prime 5785027 := fastPratt 5785027 3 23 [2, 3, 13, 74167] (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_74167 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6262787 : Nat.Prime 6262787 := fastPratt 6262787 2 23 [2, 163, 19211] (primeCons prime_2 (primeCons prime_163 (primeCons prime_19211 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_6315977 : Nat.Prime 6315977 := fastPratt 6315977 3 23 [2, 2, 2, 17, 46441] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_46441 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6580661 : Nat.Prime 6580661 := fastPratt 6580661 2 23 [2, 2, 5, 89, 3697] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_89 (primeCons prime_3697 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_6596321 : Nat.Prime 6596321 := fastPratt 6596321 6 23 [2, 2, 2, 2, 2, 5, 41227] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_41227 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7032881 : Nat.Prime 7032881 := fastPratt 7032881 3 23 [2, 2, 2, 2, 5, 87911] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_87911 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7180889 : Nat.Prime 7180889 := fastPratt 7180889 3 23 [2, 2, 2, 11, 13, 6277] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_13 (primeCons prime_6277 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7641461 : Nat.Prime 7641461 := fastPratt 7641461 2 23 [2, 2, 5, 382073] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_382073 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7708781 : Nat.Prime 7708781 := fastPratt 7708781 2 23 [2, 2, 5, 29, 13291] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_29 (primeCons prime_13291 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7740371 : Nat.Prime 7740371 := fastPratt 7740371 7 23 [2, 5, 11, 11, 6397] (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_11 (primeCons prime_6397 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7878419 : Nat.Prime 7878419 := fastPratt 7878419 2 23 [2, 3939209] (primeCons prime_2 (primeCons prime_3939209 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_8096273 : Nat.Prime 8096273 := fastPratt 8096273 3 23 [2, 2, 2, 2, 71, 7127] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_71 (primeCons prime_7127 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8638937 : Nat.Prime 8638937 := fastPratt 8638937 3 24 [2, 2, 2, 1079867] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_1079867 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8708449 : Nat.Prime 8708449 := fastPratt 8708449 19 24 [2, 2, 2, 2, 2, 3, 7, 12959] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_12959 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

end TailCertificate.Batch3
