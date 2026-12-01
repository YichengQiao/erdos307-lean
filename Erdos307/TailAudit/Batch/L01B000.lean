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
import Erdos307.TailAudit.Batch.L00B009
import Erdos307.TailAudit.Batch.L00B010
import Erdos307.TailAudit.Batch.L00B011
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B015
import Erdos307.TailAudit.Batch.L00B016
import Erdos307.TailAudit.Batch.L00B019
import Erdos307.TailAudit.Batch.L00B020
import Erdos307.TailAudit.Batch.L00B021
import Erdos307.TailAudit.Batch.L00B025
import Erdos307.TailAudit.Batch.L00B026
import Erdos307.TailAudit.Batch.L00B027
import Erdos307.TailAudit.Batch.L00B028
import Erdos307.TailAudit.Batch.L00B031
import Erdos307.TailAudit.Batch.L00B032
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_1000187 : Nat.Prime 1000187 := fastPratt 1000187 5 20 [2, 11, 11, 4133]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_11 (primeCons prime_4133 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1003193 : Nat.Prime 1003193 := fastPratt 1003193 3 20 [2, 2, 2, 125399]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_125399 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1023289 : Nat.Prime 1023289 := fastPratt 1023289 13 20 [2, 2, 2, 3, 7, 6091]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_6091 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1028873 : Nat.Prime 1028873 := fastPratt 1028873 3 20 [2, 2, 2, 13, 13, 761]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_13 (primeCons prime_13 (primeCons prime_761 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1030069 : Nat.Prime 1030069 := fastPratt 1030069 2 20 [2, 2, 3, 3, 13, 31, 71]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_31 (primeCons prime_71 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1030157 : Nat.Prime 1030157 := fastPratt 1030157 2 20 [2, 2, 257539]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_257539 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1034381 : Nat.Prime 1034381 := fastPratt 1034381 2 20 [2, 2, 5, 51719]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_51719 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1040959 : Nat.Prime 1040959 := fastPratt 1040959 6 20 [2, 3, 3, 3, 37, 521]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_37 (primeCons prime_521 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1041269 : Nat.Prime 1041269 := fastPratt 1041269 2 20 [2, 2, 260317]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_260317 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1058383 : Nat.Prime 1058383 := fastPratt 1058383 3 21 [2, 3, 3, 13, 4523]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_4523 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1071407 : Nat.Prime 1071407 := fastPratt 1071407 5 21 [2, 7, 103, 743]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_103 (primeCons prime_743 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1077697 : Nat.Prime 1077697 := fastPratt 1077697 5 21 [2, 2, 2, 2, 2, 2, 3, 3, 1871]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_1871 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1079609 : Nat.Prime 1079609 := fastPratt 1079609 3 21 [2, 2, 2, 134951]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_134951 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1082149 : Nat.Prime 1082149 := fastPratt 1082149 6 21 [2, 2, 3, 31, 2909]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_31 (primeCons prime_2909 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1084547 : Nat.Prime 1084547 := fastPratt 1084547 2 21 [2, 43, 12611]
  (primeCons prime_2 (primeCons prime_43 (primeCons prime_12611 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1085753 : Nat.Prime 1085753 := fastPratt 1085753 3 21 [2, 2, 2, 135719]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_135719 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1086523 : Nat.Prime 1086523 := fastPratt 1086523 2 21 [2, 3, 181087]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_181087 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1092733 : Nat.Prime 1092733 := fastPratt 1092733 7 21 [2, 2, 3, 41, 2221]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_41 (primeCons prime_2221 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1111183 : Nat.Prime 1111183 := fastPratt 1111183 3 21 [2, 3, 41, 4517]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_41 (primeCons prime_4517 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1113859 : Nat.Prime 1113859 := fastPratt 1113859 2 21 [2, 3, 3, 3, 20627]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_20627 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1126963 : Nat.Prime 1126963 := fastPratt 1126963 3 21 [2, 3, 3, 137, 457]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_137 (primeCons prime_457 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1128901 : Nat.Prime 1128901 := fastPratt 1128901 13 21 [2, 2, 3, 5, 5, 53, 71]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_53 (primeCons prime_71 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1134583 : Nat.Prime 1134583 := fastPratt 1134583 3 21 [2, 3, 263, 719]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_263 (primeCons prime_719 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1137781 : Nat.Prime 1137781 := fastPratt 1137781 2 21 [2, 2, 3, 3, 3, 5, 7, 7, 43]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_7 (primeCons prime_43 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1139227 : Nat.Prime 1139227 := fastPratt 1139227 13 21 [2, 3, 11, 41, 421]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_11 (primeCons prime_41 (primeCons prime_421 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1140487 : Nat.Prime 1140487 := fastPratt 1140487 5 21 [2, 3, 131, 1451]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_131 (primeCons prime_1451 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1141067 : Nat.Prime 1141067 := fastPratt 1141067 2 21 [2, 47, 61, 199]
  (primeCons prime_2 (primeCons prime_47 (primeCons prime_61 (primeCons prime_199 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1143473 : Nat.Prime 1143473 := fastPratt 1143473 3 21 [2, 2, 2, 2, 11, 73, 89]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_73 (primeCons prime_89 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1149601 : Nat.Prime 1149601 := fastPratt 1149601 14 21 [2, 2, 2, 2, 2, 3, 5, 5, 479]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_479 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1150403 : Nat.Prime 1150403 := fastPratt 1150403 2 21 [2, 11, 52291]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_52291 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1153967 : Nat.Prime 1153967 := fastPratt 1153967 5 21 [2, 11, 52453]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_52453 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1171243 : Nat.Prime 1171243 := fastPratt 1171243 2 21 [2, 3, 3, 31, 2099]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_31 (primeCons prime_2099 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1183799 : Nat.Prime 1183799 := fastPratt 1183799 7 21 [2, 7, 11, 7687]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_11 (primeCons prime_7687 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1200383 : Nat.Prime 1200383 := fastPratt 1200383 5 21 [2, 19, 31, 1019]
  (primeCons prime_2 (primeCons prime_19 (primeCons prime_31 (primeCons prime_1019 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1205663 : Nat.Prime 1205663 := fastPratt 1205663 5 21 [2, 602831]
  (primeCons prime_2 (primeCons prime_602831 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_1212773 : Nat.Prime 1212773 := fastPratt 1212773 2 21 [2, 2, 11, 43, 641]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_43 (primeCons prime_641 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1214957 : Nat.Prime 1214957 := fastPratt 1214957 2 21 [2, 2, 17, 17, 1051]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_17 (primeCons prime_1051 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1219129 : Nat.Prime 1219129 := fastPratt 1219129 11 21 [2, 2, 2, 3, 79, 643]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_79 (primeCons prime_643 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1221557 : Nat.Prime 1221557 := fastPratt 1221557 2 21 [2, 2, 7, 43627]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_43627 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1223323 : Nat.Prime 1223323 := fastPratt 1223323 5 21 [2, 3, 31, 6577]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_31 (primeCons prime_6577 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1224329 : Nat.Prime 1224329 := fastPratt 1224329 3 21 [2, 2, 2, 7, 21863]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_21863 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1230343 : Nat.Prime 1230343 := fastPratt 1230343 3 21 [2, 3, 53, 53, 73]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_53 (primeCons prime_53 (primeCons prime_73 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1232603 : Nat.Prime 1232603 := fastPratt 1232603 2 21 [2, 7, 17, 5179]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_17 (primeCons prime_5179 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1238071 : Nat.Prime 1238071 := fastPratt 1238071 14 21 [2, 3, 5, 41269]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_41269 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1238917 : Nat.Prime 1238917 := fastPratt 1238917 5 21 [2, 2, 3, 7, 7, 7, 7, 43]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_7 (primeCons prime_7 (primeCons prime_7 (primeCons prime_43 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1239971 : Nat.Prime 1239971 := fastPratt 1239971 2 21 [2, 5, 123997]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_123997 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1241573 : Nat.Prime 1241573 := fastPratt 1241573 2 21 [2, 2, 37, 8389]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_37 (primeCons prime_8389 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1244333 : Nat.Prime 1244333 := fastPratt 1244333 2 21 [2, 2, 17, 29, 631]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_29 (primeCons prime_631 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1246387 : Nat.Prime 1246387 := fastPratt 1246387 2 21 [2, 3, 31, 6701]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_31 (primeCons prime_6701 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1247243 : Nat.Prime 1247243 := fastPratt 1247243 2 21 [2, 623621]
  (primeCons prime_2 (primeCons prime_623621 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_1252661 : Nat.Prime 1252661 := fastPratt 1252661 2 21 [2, 2, 5, 62633]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_62633 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1253099 : Nat.Prime 1253099 := fastPratt 1253099 2 21 [2, 7, 11, 79, 103]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_11 (primeCons prime_79 (primeCons prime_103 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1255279 : Nat.Prime 1255279 := fastPratt 1255279 3 21 [2, 3, 209213]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_209213 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1260031 : Nat.Prime 1260031 := fastPratt 1260031 3 21 [2, 3, 5, 97, 433]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_97 (primeCons prime_433 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1263079 : Nat.Prime 1263079 := fastPratt 1263079 6 21 [2, 3, 3, 47, 1493]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_47 (primeCons prime_1493 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1263631 : Nat.Prime 1263631 := fastPratt 1263631 6 21 [2, 3, 5, 73, 577]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_73 (primeCons prime_577 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
