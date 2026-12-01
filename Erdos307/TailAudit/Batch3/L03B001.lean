import Erdos307.TailAudit.Batch2.Supported
import Erdos307.TailAudit.Batch3.L00B000
import Erdos307.TailAudit.Batch3.L00B005
import Erdos307.TailAudit.Batch3.L00B006
import Erdos307.TailAudit.Batch3.L00B007
import Erdos307.TailAudit.Batch3.L00B010
import Erdos307.TailAudit.Batch3.L00B011
import Erdos307.TailAudit.Batch3.L00B016
import Erdos307.TailAudit.Batch3.L00B018
import Erdos307.TailAudit.Batch3.L01B001
import Erdos307.TailAudit.Batch3.L01B002
import Erdos307.TailAudit.Batch3.L01B004
import Erdos307.TailAudit.Batch3.L01B005
import Erdos307.TailAudit.Batch3.L01B006
import Erdos307.TailAudit.Batch3.L01B010
import Erdos307.TailAudit.Batch3.L02B000
import Erdos307.TailAudit.Batch3.L02B001
import Erdos307.TailAudit.Batch3.L02B002
import Erdos307.TailAudit.Batch3.L02B003
import Erdos307.TailAudit.Batch3.L02B004
import Erdos307.TailAudit.Batch3.L02B005
import Erdos307.TailAudit.Prime261
namespace TailCertificate.Batch3
open TailCertificate.Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
open TailCertificate.Batch2
theorem prime_2673403485433823 : Nat.Prime 2673403485433823 := fastPratt 2673403485433823 5 52 [2, 213289, 6267091799] (primeCons prime_2 (primeCons prime_213289 (primeCons prime_6267091799 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_2913474491571173 : Nat.Prime 2913474491571173 := fastPratt 2913474491571173 2 52 [2, 2, 728368622892793] (primeCons prime_2 (primeCons prime_2 (primeCons prime_728368622892793 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_3320891839042529 : Nat.Prime 3320891839042529 := fastPratt 3320891839042529 3 52 [2, 2, 2, 2, 2, 103777869970079] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_103777869970079 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3421140210963193 : Nat.Prime 3421140210963193 := fastPratt 3421140210963193 5 52 [2, 2, 2, 3, 47, 107, 28345100177] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_47 (primeCons prime_107 (primeCons prime_28345100177 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3547065820995329 : Nat.Prime 3547065820995329 := fastPratt 3547065820995329 3 52 [2, 2, 2, 2, 2, 2, 2, 2, 17, 283, 2880009533] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_283 (primeCons prime_2880009533 (primeNil)))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_18001792534868873 : Nat.Prime 18001792534868873 := fastPratt 18001792534868873 3 54 [2, 2, 2, 2250224066858609] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2250224066858609 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_21099280420186421 : Nat.Prime 21099280420186421 := fastPratt 21099280420186421 2 55 [2, 2, 5, 15474307, 68175203] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_15474307 (primeCons prime_68175203 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_26847831206136529 : Nat.Prime 26847831206136529 := fastPratt 26847831206136529 17 55 [2, 2, 2, 2, 3, 3, 7, 26634753180691] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_26634753180691 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_33041154159649799 : Nat.Prime 33041154159649799 := fastPratt 33041154159649799 7 55 [2, 60944683, 271074953] (primeCons prime_2 (primeCons prime_60944683 (primeCons prime_271074953 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_38533994279478587 : Nat.Prime 38533994279478587 := fastPratt 38533994279478587 2 56 [2, 7, 2752428162819899] (primeCons prime_2 (primeCons prime_7 (primeCons prime_2752428162819899 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_92511399611973767 : Nat.Prime 92511399611973767 := fastPratt 92511399611973767 5 57 [2, 29, 1595024131240927] (primeCons prime_2 (primeCons prime_29 (primeCons prime_1595024131240927 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_96973121025303491 : Nat.Prime 96973121025303491 := fastPratt 96973121025303491 2 57 [2, 5, 11, 41, 71, 571, 530371739] (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_41 (primeCons prime_71 (primeCons prime_571 (primeCons prime_530371739 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_192880824165837139 : Nat.Prime 192880824165837139 := fastPratt 192880824165837139 3 58 [2, 3, 23, 1397687131636501] (primeCons prime_2 (primeCons prime_3 (primeCons prime_23 (primeCons prime_1397687131636501 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_285226173520424707 : Nat.Prime 285226173520424707 := fastPratt 285226173520424707 5 58 [2, 3, 181, 262639202136671] (primeCons prime_2 (primeCons prime_3 (primeCons prime_181 (primeCons prime_262639202136671 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_336430161076929461 : Nat.Prime 336430161076929461 := fastPratt 336430161076929461 2 59 [2, 2, 5, 209567, 80267924119] (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_209567 (primeCons prime_80267924119 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_410482500692712521 : Nat.Prime 410482500692712521 := fastPratt 410482500692712521 3 59 [2, 2, 2, 5, 23, 29, 163, 94388963653] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_23 (primeCons prime_29 (primeCons prime_163 (primeCons prime_94388963653 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_499522313788700401 : Nat.Prime 499522313788700401 := fastPratt 499522313788700401 7 59 [2, 2, 2, 2, 3, 3, 5, 5, 11, 12614199843149] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_11 (primeCons prime_12614199843149 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_625456476574229009 : Nat.Prime 625456476574229009 := fastPratt 625456476574229009 3 60 [2, 2, 2, 2, 37, 3083, 37171, 9219293] (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_37 (primeCons prime_3083 (primeCons prime_37171 (primeCons prime_9219293 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_837208046855308127 : Nat.Prime 837208046855308127 := fastPratt 837208046855308127 5 60 [2, 103, 263, 15452915331967] (primeCons prime_2 (primeCons prime_103 (primeCons prime_263 (primeCons prime_15452915331967 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1970269406055552919 : Nat.Prime 1970269406055552919 := fastPratt 1970269406055552919 6 61 [2, 3, 19, 306473, 56393434219] (primeCons prime_2 (primeCons prime_3 (primeCons prime_19 (primeCons prime_306473 (primeCons prime_56393434219 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2981128315119495631 : Nat.Prime 2981128315119495631 := fastPratt 2981128315119495631 3 62 [2, 3, 5, 31, 3205514317332791] (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_31 (primeCons prime_3205514317332791 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_460209997093035676337 : Nat.Prime 460209997093035676337 := partialOrder 460209997093035676337 3 460209997093035676336 69 [2, 2, 2, 2, 25561, 1125273847592611] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_25561 (primeCons prime_1125273847592611 (primeNil))))))) (by decide) (by decide +kernel)

theorem prime_4162746338318647092511 : Nat.Prime 4162746338318647092511 := partialOrder 4162746338318647092511 3 4162746338318647092510 72 [2, 3, 3, 5, 7, 2399, 2754286732116323] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_2399 (primeCons prime_2754286732116323 (primeNil)))))))) (by decide) (by decide +kernel)

theorem prime_154526197155675369258287 : Nat.Prime 154526197155675369258287 := partialOrder 154526197155675369258287 5 154526197155675369258286 78 [2, 13, 27739, 214258454710634249] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_13 (primeCons prime_27739 (primeCons prime_214258454710634249 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_10054276107343448626839437 : Nat.Prime 10054276107343448626839437 := partialOrder 10054276107343448626839437 2 10054276107343448626839436 84 [2, 2, 17626747, 142599710929978297] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_2 (primeCons prime_17626747 (primeCons prime_142599710929978297 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_52099719361786265247179203 : Nat.Prime 52099719361786265247179203 := partialOrder 52099719361786265247179203 3 52099719361786265247179202 86 [2, 3, 29, 89, 3364310949359825987807] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_29 (primeCons prime_89 (primeCons prime_3364310949359825987807 (primeNil)))))) (by decide) (by decide +kernel)

theorem prime_596810070707363914579589903 : Nat.Prime 596810070707363914579589903 := partialOrder 596810070707363914579589903 5 596810070707363914579589902 89 [2, 53, 229, 1873, 63443, 206906105782757] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_53 (primeCons prime_229 (primeCons prime_1873 (primeCons prime_63443 (primeCons prime_206906105782757 (primeNil))))))) (by decide) (by decide +kernel)

theorem prime_199256141347335834691248133552879334268919 : Nat.Prime 199256141347335834691248133552879334268919 := partialOrder 199256141347335834691248133552879334268919 7 199256141347335834691248133552879334268918 138 [2, 3, 1251703199, 26531334998387776042751826712247] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_1251703199 (primeCons prime_26531334998387776042751826712247 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_201269317017814125835689380783417777865794347171 : Nat.Prime 201269317017814125835689380783417777865794347171 := partialOrder 201269317017814125835689380783417777865794347171 3 201269317017814125835689380783417777865794347170 158 [2, 3, 5, 1427, 4701455664980474791770366287863064187474757] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_1427 (primeCons prime_4701455664980474791770366287863064187474757 (primeNil)))))) (by decide) (by decide +kernel)

theorem prime_62356662240140241622695826826529029215966205099557 : Nat.Prime 62356662240140241622695826826529029215966205099557 := blsCheck 62356662240140241622695826826529029215966205099557 50366661921119976825590554393464472516614302237177 9950677693222498476 1175461915937457895 629763580711 1175461915937457894 64 [2, 2, 3, 829223141101874873] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_829223141101874873 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_64072646393586299026206211577511566001013502597251 : Nat.Prime 64072646393586299026206211577511566001013502597251 := blsCheck 64072646393586299026206211577511566001013502597251 34634710546511070179576589920109133738184684804044 101951847125691519750 5492792587948628141 6164281525 5492792587948628140 67 [2, 3, 5, 5, 5, 191, 711705739097323] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_191 (primeCons prime_711705739097323 (primeNil)))))))) (by decide) (by decide +kernel)

theorem prime_1586834020327808515585968068972822501190603504178207 : Nat.Prime 1586834020327808515585968068972822501190603504178207 := partialOrder 1586834020327808515585968068972822501190603504178207 1531742085392616796150086197776492406397691680819264 1761293163240274623382920528546 101 [2, 3, 19348440557, 15171706457440769063] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_19348440557 (primeCons prime_15171706457440769063 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_512948313289793046598110405301258524335697130784674169 : Nat.Prime 512948313289793046598110405301258524335697130784674169 := partialOrder 512948313289793046598110405301258524335697130784674169 361636122796971307082628517221732112500516948035132035 203827741342759865614562393032 98 [2, 2, 2, 380209993, 67011567651892261553] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_380209993 (primeCons prime_67011567651892261553 (primeNil)))))) (by decide) (by decide +kernel)

theorem prime_23743182857969707125125550701298604252384315284372220387 : Nat.Prime 23743182857969707125125550701298604252384315284372220387 := partialOrder 23743182857969707125125550701298604252384315284372220387 5919858290436265326902901878150324650915677539722128636 1513488438846152958904303217564994 111 [2, 3, 157, 59663, 786139829, 34254948439737541] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_157 (primeCons prime_59663 (primeCons prime_786139829 (primeCons prime_34254948439737541 (primeNil))))))) (by decide) (by decide +kernel)

theorem prime_184736315661143997314923964031838170782018217798023528009 : Nat.Prime 184736315661143997314923964031838170782018217798023528009 := partialOrder 184736315661143997314923964031838170782018217798023528009 3 184736315661143997314923964031838170782018217798023528008 187 [2, 2, 2, 47, 6580661, 74661191096227165411038190456304938634882323403] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_47 (primeCons prime_6580661 (primeCons prime_74661191096227165411038190456304938634882323403 (primeNil))))))) (by decide) (by decide +kernel)

theorem prime_2157617658852674284802084848989406184322450533460519352051 : Nat.Prime 2157617658852674284802084848989406184322450533460519352051 := partialOrder 2157617658852674284802084848989406184322450533460519352051 3 2157617658852674284802084848989406184322450533460519352050 191 [2, 3, 3, 5, 5, 17, 17, 16590677884295842251457784305954680386946947585240441] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_17 (primeCons prime_17 (primeCons prime_16590677884295842251457784305954680386946947585240441 (primeNil))))))))) (by decide) (by decide +kernel)

theorem prime_113597765434729721544497726017560997331211012289698640142207 : Nat.Prime 113597765434729721544497726017560997331211012289698640142207 := partialOrder 113597765434729721544497726017560997331211012289698640142207 85630714123345505179580519454793481955664903785329524005394 4538684107151847587894598558326 102 [2, 11, 15972361066891, 12916300989463763] (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_11 (primeCons prime_15972361066891 (primeCons prime_12916300989463763 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_160971362075254989413651334687809100929947298262164038330603 : Nat.Prime 160971362075254989413651334687809100929947298262164038330603 := blsCheck 160971362075254989413651334687809100929947298262164038330603 50562305814193920641325443067749268205372928837318261596766 2485807525699663236402 1144848392124800479811 26050353554384645 1144848392124800479810 72 [2, 3, 2309, 179428867164693463] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_2309 (primeCons prime_179428867164693463 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_2856842090133968169952052869971364936849845226346748612607099 : Nat.Prime 2856842090133968169952052869971364936849845226346748612607099 := blsCheck 2856842090133968169952052869971364936849845226346748612607099 2563148803211760028192100209101483578977682951811629811777825 93316801663778232679113705366 6534033087567697865739828455 328 6534033087567697865739828454 97 [2, 3, 28801489, 539999868662914341449] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_3 (primeCons prime_28801489 (primeCons prime_539999868662914341449 (primeNil))))) (by decide) (by decide +kernel)

theorem prime_114757613983168667839474033475927873087297783095079529167717221 : Nat.Prime 114757613983168667839474033475927873087297783095079529167717221 := blsCheck 114757613983168667839474033475927873087297783095079529167717221 30762610016022036374942394480908168196663517613511135669474398 345980387664934898910796740 35236975422949661464411793 958690774 35236975422949661464411792 89 [2, 2, 3, 5, 11, 19, 383, 72036925736324679857] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_11 (primeCons prime_19 (primeCons prime_383 (primeCons prime_72036925736324679857 (primeNil))))))))) (by decide) (by decide +kernel)

end TailCertificate.Batch3
