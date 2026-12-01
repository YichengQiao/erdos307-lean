import Erdos307.TailAudit.Batch2.Supported
import Erdos307.TailAudit.Batch3.L00B000
import Erdos307.TailAudit.Batch3.L00B002
import Erdos307.TailAudit.Batch3.L00B003
import Erdos307.TailAudit.Batch3.L00B004
import Erdos307.TailAudit.Batch3.L00B008
import Erdos307.TailAudit.Batch3.L00B010
import Erdos307.TailAudit.Batch3.L00B011
import Erdos307.TailAudit.Batch3.L00B012
import Erdos307.TailAudit.Batch3.L00B014
import Erdos307.TailAudit.Batch3.L00B015
import Erdos307.TailAudit.Batch3.L00B016
import Erdos307.TailAudit.Batch3.L00B017
import Erdos307.TailAudit.Batch3.L00B018
import Erdos307.TailAudit.Prime261
namespace TailCertificate.Batch3
open TailCertificate.Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
open TailCertificate.Batch2
theorem prime_205725852358159547 : Nat.Prime 205725852358159547 := fastPratt 205725852358159547 2 58 [2, 7, 19, 7741, 18127, 5511683] (primeCons prime_2 (primeCons prime_7 (primeCons prime_19 (primeCons prime_7741 (primeCons prime_18127 (primeCons prime_5511683 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_228403155884207767 : Nat.Prime 228403155884207767 := fastPratt 228403155884207767 6 58 [2, 3, 7, 11, 3727, 8209, 16158851] (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_11 (primeCons prime_3727 (primeCons prime_8209 (primeCons prime_16158851 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_526794824794855537 : Nat.Prime 526794824794855537 := fastPratt 526794824794855537 5 59 [2, 2, 2, 2, 3, 3, 23, 37, 501317, 8575057] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_23 (primeCons prime_37 (primeCons prime_501317 (primeCons prime_8575057 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_24132042120518121151 : Nat.Prime 24132042120518121151 := partialOrder 24132042120518121151 6219682548543510919 265362902550 38 [2, 3, 3, 3, 5, 5, 433, 453961] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_433 (primeCons prime_453961 (primeNil))))))))) (by decide) (by decide +kernel)

theorem prime_41028182309266170583 : Nat.Prime 41028182309266170583 := partialOrder 41028182309266170583 13683222682583238079 217078667706 38 [2, 3, 89, 1367, 297377] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_89 (primeCons prime_1367 (primeCons prime_297377 (primeNil)))))) (by decide) (by decide +kernel)

theorem prime_160135975871186747857 : Nat.Prime 160135975871186747857 := partialOrder 160135975871186747857 146770357967496524622 110557132656 37 [2, 2, 2, 2, 3, 701, 3285697] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_701 (primeCons prime_3285697 (primeNil)))))))) (by decide) (by decide +kernel)

theorem prime_463705249262731888943 : Nat.Prime 463705249262731888943 := partialOrder 463705249262731888943 285110178579305015935 78173796794 37 [2, 53, 10037, 73477] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_53 (primeCons prime_10037 (primeCons prime_73477 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_4057763486801238319123 : Nat.Prime 4057763486801238319123 := blsCheck 4057763486801238319123 2799459437326256110076 1113531282 575482417 3272 575482416 31 [2, 3, 3, 61862849] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_61862849 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_114086972183077564650563 : Nat.Prime 114086972183077564650563 := blsCheck 114086972183077564650563 73404434312915011754032 2325500122 361960309 21096 361960308 32 [2, 11, 47, 107, 21019] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_11 (primeCons prime_47 (primeCons prime_107 (primeCons prime_21019 (primeNil)))))) (by decide) (by decide +kernel)

theorem prime_218978415551505330243751 : Nat.Prime 218978415551505330243751 := partialOrder 218978415551505330243751 95138585707427206761568 7849352231250 43 [2, 3, 5, 5, 5, 5, 5, 418632119] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_418632119 (primeNil))))))))) (by decide) (by decide +kernel)

theorem prime_8513286861315098994549533 : Nat.Prime 8513286861315098994549533 := partialOrder 8513286861315098994549533 8131688068476203897562360 432161952320036 49 [2, 2, 31, 127, 1607, 17076751] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_2 (primeCons prime_31 (primeCons prime_127 (primeCons prime_1607 (primeCons prime_17076751 (primeNil))))))) (by decide) (by decide +kernel)

theorem prime_1139198727312343578996365171937178973 : Nat.Prime 1139198727312343578996365171937178973 := blsCheck 1139198727312343578996365171937178973 859049626159291089397893775776421354 217418717980196 151292405044871 24099366 151292405044870 48 [2, 2, 234089, 232196641] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_2 (primeCons prime_234089 (primeCons prime_232196641 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_1655571090783520314797102478819033937838011792999 : Nat.Prime 1655571090783520314797102478819033937838011792999 := blsCheck 1655571090783520314797102478819033937838011792999 1132664116619019461973454405594572349182026876498 13551405796163754 13226075641307147 9015278208235510 13226075641307145 54 [2, 3, 3, 1524143, 493953571] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_1524143 (primeCons prime_493953571 (primeNil)))))) (by decide) (by decide +kernel)

theorem prime_67860759911483435252718516804618118961094157971091289639 : Nat.Prime 67860759911483435252718516804618118961094157971091289639 := blsCheck 67860759911483435252718516804618118961094157971091289639 47532552845317150774124257294797396405906394744538975493 303940301436798398516858 102340851571514211214791 734585140 102340851571514211214790 79 [2, 7, 7, 7, 41, 287219, 4396417, 8557921] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_7 (primeCons prime_41 (primeCons prime_287219 (primeCons prime_4396417 (primeCons prime_8557921 (primeNil))))))))) (by decide) (by decide +kernel)

theorem prime_32017185513271331316363051183510063809662956517400675759769395141202920864138692689877862324102003285349329 : Nat.Prime 32017185513271331316363051183510063809662956517400675759769395141202920864138692689877862324102003285349329 := blsCheck 32017185513271331316363051183510063809662956517400675759769395141202920864138692689877862324102003285349329 11269812171184572203379500959191019889222716246529086799293555943682499162712037888931775169808696018251490 41107239745073684574769766426801018209264 11048964939717070271975250744537547564707 18947264620450356055489330 11048964939717070271975250744537547564706 135 [2, 2, 2, 2, 47, 569, 2161, 485209, 2767231, 33109999937210011087] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_47 (primeCons prime_569 (primeCons prime_2161 (primeCons prime_485209 (primeCons prime_2767231 (primeCons prime_33109999937210011087 (primeNil))))))))))) (by decide) (by decide +kernel)

end TailCertificate.Batch3
