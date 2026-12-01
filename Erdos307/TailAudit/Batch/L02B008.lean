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
import Erdos307.TailAudit.Batch.L00B011
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B018
import Erdos307.TailAudit.Batch.L00B019
import Erdos307.TailAudit.Batch.L00B020
import Erdos307.TailAudit.Batch.L00B021
import Erdos307.TailAudit.Batch.L00B023
import Erdos307.TailAudit.Batch.L00B024
import Erdos307.TailAudit.Batch.L00B025
import Erdos307.TailAudit.Batch.L00B026
import Erdos307.TailAudit.Batch.L00B028
import Erdos307.TailAudit.Batch.L00B029
import Erdos307.TailAudit.Batch.L00B031
import Erdos307.TailAudit.Batch.L00B033
import Erdos307.TailAudit.Batch.L01B000
import Erdos307.TailAudit.Batch.L01B001
import Erdos307.TailAudit.Batch.L01B002
import Erdos307.TailAudit.Batch.L01B004
import Erdos307.TailAudit.Batch.L01B006
import Erdos307.TailAudit.Batch.L01B007
import Erdos307.TailAudit.Batch.L01B008
import Erdos307.TailAudit.Batch.L01B009
import Erdos307.TailAudit.Batch.L01B010
import Erdos307.TailAudit.Batch.L01B011
import Erdos307.TailAudit.Batch.L01B012
import Erdos307.TailAudit.Batch.L01B013
import Erdos307.TailAudit.Batch.L01B014
import Erdos307.TailAudit.Batch.L01B015
import Erdos307.TailAudit.Batch.L01B016
import Erdos307.TailAudit.Batch.L01B017
import Erdos307.TailAudit.Batch.L01B018
import Erdos307.TailAudit.Batch.L01B019
import Erdos307.TailAudit.Batch.L01B020
import Erdos307.TailAudit.Batch.L01B021
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_34920720407687 : Nat.Prime 34920720407687 := fastPratt 34920720407687 5 45 [2, 73, 130409, 1834099]
  (primeCons prime_2 (primeCons prime_73 (primeCons prime_130409 (primeCons prime_1834099 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_38173036816591 : Nat.Prime 38173036816591 := fastPratt 38173036816591 3 46 [2, 3, 5, 13, 59, 541, 3066499]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_13 (primeCons prime_59 (primeCons prime_541 (primeCons prime_3066499 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_39521805907657 : Nat.Prime 39521805907657 := fastPratt 39521805907657 10 46 [2, 2, 2, 3, 139, 11847064121]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_139 (primeCons prime_11847064121 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_40500501336679 : Nat.Prime 40500501336679 := fastPratt 40500501336679 3 46 [2, 3, 79, 85444095647]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_79 (primeCons prime_85444095647 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_43023000764299 : Nat.Prime 43023000764299 := fastPratt 43023000764299 3 46 [2, 3, 7170500127383]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7170500127383 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_43398990599947 : Nat.Prime 43398990599947 := fastPratt 43398990599947 2 46 [2, 3, 597221, 12111371]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_597221 (primeCons prime_12111371 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_54235653232889 : Nat.Prime 54235653232889 := fastPratt 54235653232889 3 46 [2, 2, 2, 1171, 4673, 1238917]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_1171 (primeCons prime_4673 (primeCons prime_1238917 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_59925071302141 : Nat.Prime 59925071302141 := fastPratt 59925071302141 2 46 [2, 2, 3, 5, 11, 28499, 3185921]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_11 (primeCons prime_28499 (primeCons prime_3185921 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_62505402094847 : Nat.Prime 62505402094847 := fastPratt 62505402094847 5 46 [2, 179, 541, 322728457]
  (primeCons prime_2 (primeCons prime_179 (primeCons prime_541 (primeCons prime_322728457 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_65301312349913 : Nat.Prime 65301312349913 := fastPratt 65301312349913 3 46 [2, 2, 2, 8162664043739]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_8162664043739 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_65766140429651 : Nat.Prime 65766140429651 := fastPratt 65766140429651 2 46 [2, 5, 5, 29, 6869, 6602993]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_29 (primeCons prime_6869 (primeCons prime_6602993 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_70128734521691 : Nat.Prime 70128734521691 := fastPratt 70128734521691 2 46 [2, 5, 13, 43, 4127, 3039833]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_13 (primeCons prime_43 (primeCons prime_4127 (primeCons prime_3039833 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_70564136039179 : Nat.Prime 70564136039179 := fastPratt 70564136039179 2 47 [2, 3, 305351, 38515313]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_305351 (primeCons prime_38515313 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_76834198976243 : Nat.Prime 76834198976243 := fastPratt 76834198976243 2 47 [2, 6521, 5891289601]
  (primeCons prime_2 (primeCons prime_6521 (primeCons prime_5891289601 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_77915544273197 : Nat.Prime 77915544273197 := fastPratt 77915544273197 2 47 [2, 2, 7, 17, 46261, 3538361]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_17 (primeCons prime_46261 (primeCons prime_3538361 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_87623928621847 : Nat.Prime 87623928621847 := fastPratt 87623928621847 7 47 [2, 3, 3, 3, 3, 136261, 3969503]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_136261 (primeCons prime_3969503 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_93981752117333 : Nat.Prime 93981752117333 := fastPratt 93981752117333 2 47 [2, 2, 163, 6781, 21257011]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_163 (primeCons prime_6781 (primeCons prime_21257011 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_97172919854161 : Nat.Prime 97172919854161 := fastPratt 97172919854161 22 47 [2, 2, 2, 2, 3, 5, 404887166059]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_404887166059 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_102033839486809 : Nat.Prime 102033839486809 := fastPratt 102033839486809 7 47 [2, 2, 2, 3, 3, 3, 743, 635772391]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_743 (primeCons prime_635772391 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_102345091837669 : Nat.Prime 102345091837669 := fastPratt 102345091837669 2 47 [2, 2, 3, 3, 145543, 19533191]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_145543 (primeCons prime_19533191 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_111785168785753 : Nat.Prime 111785168785753 := fastPratt 111785168785753 10 47 [2, 2, 2, 3, 3, 7, 11, 20163269983]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_11 (primeCons prime_20163269983 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_117727089668899 : Nat.Prime 117727089668899 := fastPratt 117727089668899 2 47 [2, 3, 11699, 1677167417]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_11699 (primeCons prime_1677167417 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_126909994162417 : Nat.Prime 126909994162417 := fastPratt 126909994162417 5 47 [2, 2, 2, 2, 3, 91141, 29009537]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_91141 (primeCons prime_29009537 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_128636668755923 : Nat.Prime 128636668755923 := fastPratt 128636668755923 2 47 [2, 101, 3677, 173188793]
  (primeCons prime_2 (primeCons prime_101 (primeCons prime_3677 (primeCons prime_173188793 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_139208690127257 : Nat.Prime 139208690127257 := fastPratt 139208690127257 3 47 [2, 2, 2, 62507, 278386201]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_62507 (primeCons prime_278386201 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_151649452780493 : Nat.Prime 151649452780493 := fastPratt 151649452780493 2 48 [2, 2, 37912363195123]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_37912363195123 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_162743840304547 : Nat.Prime 162743840304547 := fastPratt 162743840304547 2 48 [2, 3, 17, 159769, 9986467]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_159769 (primeCons prime_9986467 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_163760747549411 : Nat.Prime 163760747549411 := fastPratt 163760747549411 10 48 [2, 5, 11, 29, 29569, 1736131]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_29 (primeCons prime_29569 (primeCons prime_1736131 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_182925965004983 : Nat.Prime 182925965004983 := fastPratt 182925965004983 7 48 [2, 17, 569, 7723, 1224329]
  (primeCons prime_2 (primeCons prime_17 (primeCons prime_569 (primeCons prime_7723 (primeCons prime_1224329 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_207522122167709 : Nat.Prime 207522122167709 := fastPratt 207522122167709 2 48 [2, 2, 17, 101, 30215801131]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_101 (primeCons prime_30215801131 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_212383295078389 : Nat.Prime 212383295078389 := fastPratt 212383295078389 2 48 [2, 2, 3, 7, 23, 60637, 1812907]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_23 (primeCons prime_60637 (primeCons prime_1812907 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_237110177877319 : Nat.Prime 237110177877319 := fastPratt 237110177877319 3 48 [2, 3, 3, 7477, 1761774463]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7477 (primeCons prime_1761774463 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_265457101641163 : Nat.Prime 265457101641163 := fastPratt 265457101641163 2 48 [2, 3, 109597, 403686691]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_109597 (primeCons prime_403686691 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_299539219724869 : Nat.Prime 299539219724869 := fastPratt 299539219724869 2 49 [2, 2, 3, 141637, 176236447]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_141637 (primeCons prime_176236447 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_343327269405451 : Nat.Prime 343327269405451 := fastPratt 343327269405451 10 49 [2, 3, 5, 5, 11, 53, 3925983641]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_11 (primeCons prime_53 (primeCons prime_3925983641 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_354091954415729 : Nat.Prime 354091954415729 := fastPratt 354091954415729 3 49 [2, 2, 2, 2, 786173, 28149971]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_786173 (primeCons prime_28149971 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_410602926599399 : Nat.Prime 410602926599399 := fastPratt 410602926599399 7 49 [2, 13, 1071407, 14739889]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_1071407 (primeCons prime_14739889 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_424538568542663 : Nat.Prime 424538568542663 := fastPratt 424538568542663 5 49 [2, 7, 7, 117529, 36859211]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_117529 (primeCons prime_36859211 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_425086513587053 : Nat.Prime 425086513587053 := fastPratt 425086513587053 2 49 [2, 2, 2843, 37380101441]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2843 (primeCons prime_37380101441 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_463295954563307 : Nat.Prime 463295954563307 := fastPratt 463295954563307 2 49 [2, 231647977281653]
  (primeCons prime_2 (primeCons prime_231647977281653 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_491107582487999 : Nat.Prime 491107582487999 := fastPratt 491107582487999 7 49 [2, 7, 31, 167, 6775953841]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_31 (primeCons prime_167 (primeCons prime_6775953841 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_498302165395721 : Nat.Prime 498302165395721 := fastPratt 498302165395721 6 49 [2, 2, 2, 5, 7, 1779650590699]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_7 (primeCons prime_1779650590699 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_557974029565247 : Nat.Prime 557974029565247 := fastPratt 557974029565247 5 49 [2, 7, 433, 13591, 6772463]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_433 (primeCons prime_13591 (primeCons prime_6772463 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_558480148120933 : Nat.Prime 558480148120933 := fastPratt 558480148120933 5 49 [2, 2, 3, 39373, 1182028607]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_39373 (primeCons prime_1182028607 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_595275275301739 : Nat.Prime 595275275301739 := fastPratt 595275275301739 2 50 [2, 3, 33247, 2984105209]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_33247 (primeCons prime_2984105209 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_595557687640567 : Nat.Prime 595557687640567 := fastPratt 595557687640567 5 50 [2, 3, 7, 31, 41, 131, 85164323]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_31 (primeCons prime_41 (primeCons prime_131 (primeCons prime_85164323 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_714818132356513 : Nat.Prime 714818132356513 := fastPratt 714818132356513 5 50 [2, 2, 2, 2, 2, 3, 17, 281, 1558723511]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_281 (primeCons prime_1558723511 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_918012911062847 : Nat.Prime 918012911062847 := fastPratt 918012911062847 5 50 [2, 363731, 1261939333]
  (primeCons prime_2 (primeCons prime_363731 (primeCons prime_1261939333 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_967075084137521 : Nat.Prime 967075084137521 := fastPratt 967075084137521 3 50 [2, 2, 2, 2, 5, 1453, 8319641123]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_1453 (primeCons prime_8319641123 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1074531554243779 : Nat.Prime 1074531554243779 := fastPratt 1074531554243779 2 50 [2, 3, 43, 53171, 78329371]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_43 (primeCons prime_53171 (primeCons prime_78329371 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1227845183754559 : Nat.Prime 1227845183754559 := fastPratt 1227845183754559 3 51 [2, 3, 193, 223, 4754777387]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_193 (primeCons prime_223 (primeCons prime_4754777387 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1562947561105193 : Nat.Prime 1562947561105193 := fastPratt 1562947561105193 3 51 [2, 2, 2, 37, 1861, 2089, 1358213]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_37 (primeCons prime_1861 (primeCons prime_2089 (primeCons prime_1358213 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1588048157915627 : Nat.Prime 1588048157915627 := fastPratt 1588048157915627 2 51 [2, 11, 2251, 4127, 7770179]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_2251 (primeCons prime_4127 (primeCons prime_7770179 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1599779257829989 : Nat.Prime 1599779257829989 := fastPratt 1599779257829989 2 51 [2, 2, 3, 49807, 2676630557]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_49807 (primeCons prime_2676630557 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1936808746625789 : Nat.Prime 1936808746625789 := fastPratt 1936808746625789 2 51 [2, 2, 7, 7, 1650301, 5987803]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_1650301 (primeCons prime_5987803 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2336868230324429 : Nat.Prime 2336868230324429 := fastPratt 2336868230324429 2 52 [2, 2, 584217057581107]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_584217057581107 (primeNil)))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
