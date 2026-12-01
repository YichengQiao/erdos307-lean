import Erdos307.TailAudit.Batch.Core
import Erdos307.TailAudit.Batch.L00B000
import Erdos307.TailAudit.Batch.L00B001
import Erdos307.TailAudit.Batch.L00B002
import Erdos307.TailAudit.Batch.L00B003
import Erdos307.TailAudit.Batch.L00B005
import Erdos307.TailAudit.Batch.L00B006
import Erdos307.TailAudit.Batch.L00B007
import Erdos307.TailAudit.Batch.L00B008
import Erdos307.TailAudit.Batch.L00B010
import Erdos307.TailAudit.Batch.L00B011
import Erdos307.TailAudit.Batch.L00B012
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B015
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B020
import Erdos307.TailAudit.Batch.L00B022
import Erdos307.TailAudit.Batch.L00B023
import Erdos307.TailAudit.Batch.L00B024
import Erdos307.TailAudit.Batch.L00B025
import Erdos307.TailAudit.Batch.L00B027
import Erdos307.TailAudit.Batch.L00B029
import Erdos307.TailAudit.Batch.L00B030
import Erdos307.TailAudit.Batch.L00B031
import Erdos307.TailAudit.Batch.L00B033
import Erdos307.TailAudit.Batch.L01B001
import Erdos307.TailAudit.Batch.L01B002
import Erdos307.TailAudit.Batch.L01B004
import Erdos307.TailAudit.Batch.L01B005
import Erdos307.TailAudit.Batch.L01B006
import Erdos307.TailAudit.Batch.L01B008
import Erdos307.TailAudit.Batch.L01B010
import Erdos307.TailAudit.Batch.L01B013
import Erdos307.TailAudit.Batch.L01B014
import Erdos307.TailAudit.Batch.L01B016
import Erdos307.TailAudit.Batch.L01B017
import Erdos307.TailAudit.Batch.L02B000
import Erdos307.TailAudit.Batch.L02B001
import Erdos307.TailAudit.Batch.L02B002
import Erdos307.TailAudit.Batch.L02B003
import Erdos307.TailAudit.Batch.L02B004
import Erdos307.TailAudit.Batch.L02B005
import Erdos307.TailAudit.Batch.L02B006
import Erdos307.TailAudit.Batch.L02B007
import Erdos307.TailAudit.Batch.L02B008
import Erdos307.TailAudit.Batch.L02B009
import Erdos307.TailAudit.Batch.L02B010
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_215991785888117971 : Nat.Prime 215991785888117971 := fastPratt 215991785888117971 2 58 [2, 3, 5, 1489, 4835276155991]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_1489 (primeCons prime_4835276155991 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_246268961453281861 : Nat.Prime 246268961453281861 := fastPratt 246268961453281861 2 58 [2, 2, 3, 3, 5, 31, 559123, 78934729]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_31 (primeCons prime_559123 (primeCons prime_78934729 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_506300107936732171 : Nat.Prime 506300107936732171 := fastPratt 506300107936732171 12 59 [2, 3, 5, 17, 3319, 299109764893]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_17 (primeCons prime_3319 (primeCons prime_299109764893 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_666120022677797453 : Nat.Prime 666120022677797453 := fastPratt 666120022677797453 2 60 [2, 2, 166530005669449363]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_166530005669449363 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1454937579473031611 : Nat.Prime 1454937579473031611 := fastPratt 1454937579473031611 2 61 [2, 5, 11, 8689, 1522235616059]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_8689 (primeCons prime_1522235616059 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1933249602862472171 : Nat.Prime 1933249602862472171 := fastPratt 1933249602862472171 6 61 [2, 5, 67, 71387, 40419784673]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_67 (primeCons prime_71387 (primeCons prime_40419784673 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2299913131314831589 : Nat.Prime 2299913131314831589 := fastPratt 2299913131314831589 2 61 [2, 2, 3, 3, 3, 3, 1061, 6690383900917]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_1061 (primeCons prime_6690383900917 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3010497112752368887 : Nat.Prime 3010497112752368887 := fastPratt 3010497112752368887 6 62 [2, 3, 3, 19, 19, 463295954563307]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_19 (primeCons prime_19 (primeCons prime_463295954563307 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3109271950159360121 : Nat.Prime 3109271950159360121 := fastPratt 3109271950159360121 3 62 [2, 2, 2, 5, 23, 3379643424086261]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_23 (primeCons prime_3379643424086261 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_4205690696100084277 : Nat.Prime 4205690696100084277 := fastPratt 4205690696100084277 2 62 [2, 2, 3, 350474224675007023]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_350474224675007023 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11505579364817829619 : Nat.Prime 11505579364817829619 := fastPratt 11505579364817829619 3 64 [2, 3, 1917596560802971603]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_1917596560802971603 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_11533548883047321329 : Nat.Prime 11533548883047321329 := fastPratt 11533548883047321329 3 64 [2, 2, 2, 2, 11, 113, 149, 3892114256969]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_113 (primeCons prime_149 (primeCons prime_3892114256969 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_16472269042023485573 : Nat.Prime 16472269042023485573 := fastPratt 16472269042023485573 2 64 [2, 2, 7, 823, 714818132356513]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_823 (primeCons prime_714818132356513 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_34604678903814946559 : Nat.Prime 34604678903814946559 := fastPratt 34604678903814946559 23 65 [2, 555672437, 31137660067]
  (primeCons prime_2 (primeCons prime_555672437 (primeCons prime_31137660067 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_58444892410079432039 : Nat.Prime 58444892410079432039 := fastPratt 58444892410079432039 17 66 [2, 29222446205039716019]
  (primeCons prime_2 (primeCons prime_29222446205039716019 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_65188568298489135593 : Nat.Prime 65188568298489135593 := fastPratt 65188568298489135593 3 66 [2, 2, 2, 17, 2927, 163760747549411]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_2927 (primeCons prime_163760747549411 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_95851874921678485067 : Nat.Prime 95851874921678485067 := fastPratt 95851874921678485067 2 67 [2, 7229, 983777, 6739004201]
  (primeCons prime_2 (primeCons prime_7229 (primeCons prime_983777 (primeCons prime_6739004201 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_98577550617983711921 : Nat.Prime 98577550617983711921 := fastPratt 98577550617983711921 3 67 [2, 2, 2, 2, 5, 3001, 410602926599399]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_3001 (primeCons prime_410602926599399 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_116083801651558934087 : Nat.Prime 116083801651558934087 := fastPratt 116083801651558934087 5 67 [2, 9803, 5920830442291081]
  (primeCons prime_2 (primeCons prime_9803 (primeCons prime_5920830442291081 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_511784296376947991641 : Nat.Prime 511784296376947991641 := fastPratt 511784296376947991641 7 69 [2, 2, 2, 3, 3, 5, 291948941, 4869423539]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_291948941 (primeCons prime_4869423539 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_853447705428197634439 : Nat.Prime 853447705428197634439 := fastPratt 853447705428197634439 3 70 [2, 3, 3512087, 40500501336679]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3512087 (primeCons prime_40500501336679 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1686131469317537033951 : Nat.Prime 1686131469317537033951 := fastPratt 1686131469317537033951 11 71 [2, 5, 5, 157, 89477, 2400547825111]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_157 (primeCons prime_89477 (primeCons prime_2400547825111 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3930448937738927719267 : Nat.Prime 3930448937738927719267 := fastPratt 3930448937738927719267 11 72 [2, 3, 3, 3, 3, 3, 3, 3, 4231, 212383295078389]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_4231 (primeCons prime_212383295078389 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3952729219596903035561 : Nat.Prime 3952729219596903035561 := fastPratt 3952729219596903035561 3 72 [2, 2, 2, 5, 97, 13259, 76834198976243]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_97 (primeCons prime_13259 (primeCons prime_76834198976243 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_14500510476351938286569 : Nat.Prime 14500510476351938286569 := fastPratt 14500510476351938286569 3 74 [2, 2, 2, 79, 254299867, 90223585097]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_79 (primeCons prime_254299867 (primeCons prime_90223585097 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_25858855528837364818397 : Nat.Prime 25858855528837364818397 := fastPratt 25858855528837364818397 2 75 [2, 2, 53, 383, 4877, 65301312349913]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_53 (primeCons prime_383 (primeCons prime_4877 (primeCons prime_65301312349913 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_78964630126804355525639 : Nat.Prime 78964630126804355525639 := fastPratt 78964630126804355525639 11 77 [2, 151, 6849659, 38173036816591]
  (primeCons prime_2 (primeCons prime_151 (primeCons prime_6849659 (primeCons prime_38173036816591 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_95247669072254777907767 : Nat.Prime 95247669072254777907767 := fastPratt 95247669072254777907767 5 77 [2, 7, 7, 971914990533212019467]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_971914990533212019467 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_114242124661215008296571 : Nat.Prime 114242124661215008296571 := fastPratt 114242124661215008296571 6 77 [2, 5, 163, 993241, 70564136039179]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_163 (primeCons prime_993241 (primeCons prime_70564136039179 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_139866845711649302754223 : Nat.Prime 139866845711649302754223 := fastPratt 139866845711649302754223 11 77 [2, 3, 11, 13, 8111681, 20096324262739]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_11 (primeCons prime_13 (primeCons prime_8111681 (primeCons prime_20096324262739 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_144731534174491544057369 : Nat.Prime 144731534174491544057369 := fastPratt 144731534174491544057369 3 77 [2, 2, 2, 675656867, 26776079183713]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_675656867 (primeCons prime_26776079183713 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_165881502606164671766329 : Nat.Prime 165881502606164671766329 := fastPratt 165881502606164671766329 19 78 [2, 2, 2, 3, 7, 53, 293, 63583611080254099]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_53 (primeCons prime_293 (primeCons prime_63583611080254099 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_209348425403541231686933 : Nat.Prime 209348425403541231686933 := fastPratt 209348425403541231686933 2 78 [2, 2, 797, 4400129, 14924025312841]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_797 (primeCons prime_4400129 (primeCons prime_14924025312841 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_287996878556545349502667 : Nat.Prime 287996878556545349502667 := fastPratt 287996878556545349502667 3 78 [2, 3, 3, 3, 11057, 356037853, 1354754299]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_11057 (primeCons prime_356037853 (primeCons prime_1354754299 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_388756441371556467864049 : Nat.Prime 388756441371556467864049 := fastPratt 388756441371556467864049 7 79 [2, 2, 2, 2, 3, 73, 110946472994165658637]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_73 (primeCons prime_110946472994165658637 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_398993289651772941855413 : Nat.Prime 398993289651772941855413 := fastPratt 398993289651772941855413 2 79 [2, 2, 19, 5249911705944380813887]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_19 (primeCons prime_5249911705944380813887 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_674897906673278545214341 : Nat.Prime 674897906673278545214341 := fastPratt 674897906673278545214341 7 80 [2, 2, 3, 3, 5, 61, 733, 10159, 8254310584339]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_61 (primeCons prime_733 (primeCons prime_10159 (primeCons prime_8254310584339 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_829308687450122792489399 : Nat.Prime 829308687450122792489399 := fastPratt 829308687450122792489399 7 80 [2, 414654343725061396244699]
  (primeCons prime_2 (primeCons prime_414654343725061396244699 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_1080667758335017245610757 : Nat.Prime 1080667758335017245610757 := fastPratt 1080667758335017245610757 2 80 [2, 2, 7, 11, 67, 54151, 967075084137521]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_11 (primeCons prime_67 (primeCons prime_54151 (primeCons prime_967075084137521 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2067744435786908189413229 : Nat.Prime 2067744435786908189413229 := fastPratt 2067744435786908189413229 2 81 [2, 2, 7, 27673, 237691, 11227158364207]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_27673 (primeCons prime_237691 (primeCons prime_11227158364207 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8628335390617029998461949 : Nat.Prime 8628335390617029998461949 := fastPratt 8628335390617029998461949 2 83 [2, 2, 67, 3559, 16131803, 560765551193]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_67 (primeCons prime_3559 (primeCons prime_16131803 (primeCons prime_560765551193 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_11678682938920806232602221 : Nat.Prime 11678682938920806232602221 := fastPratt 11678682938920806232602221 3 84 [2, 2, 5, 7, 317, 471193, 558480148120933]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_7 (primeCons prime_317 (primeCons prime_471193 (primeCons prime_558480148120933 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_13342342517727606127454077 : Nat.Prime 13342342517727606127454077 := fastPratt 13342342517727606127454077 2 84 [2, 2, 3, 3, 108557, 3880381, 879827196223]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_108557 (primeCons prime_3880381 (primeCons prime_879827196223 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_17197188946029050502200399 : Nat.Prime 17197188946029050502200399 := fastPratt 17197188946029050502200399 7 84 [2, 7, 20498442677, 59925071302141]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_20498442677 (primeCons prime_59925071302141 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_26213724185705533949843491 : Nat.Prime 26213724185705533949843491 := fastPratt 26213724185705533949843491 3 85 [2, 3, 5, 7, 7, 1117, 2521, 50387, 125680202113]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_7 (primeCons prime_1117 (primeCons prime_2521 (primeCons prime_50387 (primeCons prime_125680202113 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_27520064889989159890224499 : Nat.Prime 27520064889989159890224499 := fastPratt 27520064889989159890224499 2 85 [2, 3, 13, 10103495593, 34920720407687]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_10103495593 (primeCons prime_34920720407687 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_33031009584417678572188693 : Nat.Prime 33031009584417678572188693 := fastPratt 33031009584417678572188693 2 85 [2, 2, 3, 3, 11, 21319, 17355529, 225435328777]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_11 (primeCons prime_21319 (primeCons prime_17355529 (primeCons prime_225435328777 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_90142955757794978335558333 : Nat.Prime 90142955757794978335558333 := fastPratt 90142955757794978335558333 13 87 [2, 2, 3, 3, 3, 3, 97, 149, 229, 4924391, 17070284929]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_97 (primeCons prime_149 (primeCons prime_229 (primeCons prime_4924391 (primeCons prime_17070284929 (primeNil)))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_162583732486225209192936289 : Nat.Prime 162583732486225209192936289 := fastPratt 162583732486225209192936289 11 88 [2, 2, 2, 2, 2, 3, 298578133141, 5672151972133]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_298578133141 (primeCons prime_5672151972133 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1388866707749368053355912271 : Nat.Prime 1388866707749368053355912271 := fastPratt 1388866707749368053355912271 11 91 [2, 5, 35663549, 391950049, 9935855927]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_35663549 (primeCons prime_391950049 (primeCons prime_9935855927 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_43256904363111929901779895677 : Nat.Prime 43256904363111929901779895677 := fastPratt 43256904363111929901779895677 2 96 [2, 2, 883, 1361, 136189, 468191, 141127459687]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_883 (primeCons prime_1361 (primeCons prime_136189 (primeCons prime_468191 (primeCons prime_141127459687 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_291006222576431047064671932057919 : Nat.Prime 291006222576431047064671932057919 := fastPratt 291006222576431047064671932057919 3 108 [2, 3, 73, 239, 11624687, 8278291669, 28887387833]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_73 (primeCons prime_239 (primeCons prime_11624687 (primeCons prime_8278291669 (primeCons prime_28887387833 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1523712266826722722962130883860471 : Nat.Prime 1523712266826722722962130883860471 := fastPratt 1523712266826722722962130883860471 3 111 [2, 3, 5, 19, 59, 96059, 1545547, 1777267, 171712986559]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_19 (primeCons prime_59 (primeCons prime_96059 (primeCons prime_1545547 (primeCons prime_1777267 (primeCons prime_171712986559 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3031178748514934617826803983662497 : Nat.Prime 3031178748514934617826803983662497 := fastPratt 3031178748514934617826803983662497 7 112 [2, 2, 2, 2, 2, 3, 3, 131, 20357, 386333, 308120237, 33155223331]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_131 (primeCons prime_20357 (primeCons prime_386333 (primeCons prime_308120237 (primeCons prime_33155223331 (primeNil))))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_664530362914708158651846837648265529 : Nat.Prime 664530362914708158651846837648265529 := fastPratt 664530362914708158651846837648265529 3 119 [2, 2, 2, 821, 997, 27893, 5428403, 47456909, 14122766213]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_821 (primeCons prime_997 (primeCons prime_27893 (primeCons prime_5428403 (primeCons prime_47456909 (primeCons prime_14122766213 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_678213938072526991029446908799512603 : Nat.Prime 678213938072526991029446908799512603 := fastPratt 678213938072526991029446908799512603 2 120 [2, 3, 3, 13, 19, 47, 3766633687, 861679990854530094683]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_19 (primeCons prime_47 (primeCons prime_3766633687 (primeCons prime_861679990854530094683 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
