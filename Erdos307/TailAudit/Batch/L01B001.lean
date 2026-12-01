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
import Erdos307.TailAudit.Batch.L00B012
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B014
import Erdos307.TailAudit.Batch.L00B015
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B018
import Erdos307.TailAudit.Batch.L00B021
import Erdos307.TailAudit.Batch.L00B022
import Erdos307.TailAudit.Batch.L00B023
import Erdos307.TailAudit.Batch.L00B025
import Erdos307.TailAudit.Batch.L00B026
import Erdos307.TailAudit.Batch.L00B028
import Erdos307.TailAudit.Batch.L00B032
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_1269901 : Nat.Prime 1269901 := fastPratt 1269901 2 21 [2, 2, 3, 3, 5, 5, 17, 83]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_17 (primeCons prime_83 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1274129 : Nat.Prime 1274129 := fastPratt 1274129 3 21 [2, 2, 2, 2, 79633]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_79633 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1276603 : Nat.Prime 1276603 := fastPratt 1276603 2 21 [2, 3, 263, 809]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_263 (primeCons prime_809 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1278397 : Nat.Prime 1278397 := fastPratt 1278397 2 21 [2, 2, 3, 3, 3, 7, 19, 89]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_19 (primeCons prime_89 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1281263 : Nat.Prime 1281263 := fastPratt 1281263 5 21 [2, 640631]
  (primeCons prime_2 (primeCons prime_640631 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_1286633 : Nat.Prime 1286633 := fastPratt 1286633 3 21 [2, 2, 2, 160829]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_160829 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1293841 : Nat.Prime 1293841 := fastPratt 1293841 11 21 [2, 2, 2, 2, 3, 3, 3, 5, 599]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_599 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1297217 : Nat.Prime 1297217 := fastPratt 1297217 3 21 [2, 2, 2, 2, 2, 2, 20269]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_20269 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1301437 : Nat.Prime 1301437 := fastPratt 1301437 2 21 [2, 2, 3, 3, 36151]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_36151 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1308719 : Nat.Prime 1308719 := fastPratt 1308719 11 21 [2, 103, 6353]
  (primeCons prime_2 (primeCons prime_103 (primeCons prime_6353 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1317971 : Nat.Prime 1317971 := fastPratt 1317971 2 21 [2, 5, 131797]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_131797 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1318267 : Nat.Prime 1318267 := fastPratt 1318267 2 21 [2, 3, 3, 73237]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_73237 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1320433 : Nat.Prime 1320433 := fastPratt 1320433 5 21 [2, 2, 2, 2, 3, 27509]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_27509 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1320749 : Nat.Prime 1320749 := fastPratt 1320749 2 21 [2, 2, 11, 13, 2309]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_13 (primeCons prime_2309 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1321247 : Nat.Prime 1321247 := fastPratt 1321247 5 21 [2, 59, 11197]
  (primeCons prime_2 (primeCons prime_59 (primeCons prime_11197 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1346987 : Nat.Prime 1346987 := fastPratt 1346987 2 21 [2, 19, 35447]
  (primeCons prime_2 (primeCons prime_19 (primeCons prime_35447 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1350247 : Nat.Prime 1350247 := fastPratt 1350247 6 21 [2, 3, 139, 1619]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_139 (primeCons prime_1619 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1358213 : Nat.Prime 1358213 := fastPratt 1358213 2 21 [2, 2, 83, 4091]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_83 (primeCons prime_4091 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1359361 : Nat.Prime 1359361 := fastPratt 1359361 7 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 59]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_59 (primeNil)))))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1377577 : Nat.Prime 1377577 := fastPratt 1377577 5 21 [2, 2, 2, 3, 3, 19, 19, 53]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_19 (primeCons prime_19 (primeCons prime_53 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1379509 : Nat.Prime 1379509 := fastPratt 1379509 7 21 [2, 2, 3, 13, 37, 239]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_37 (primeCons prime_239 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1380083 : Nat.Prime 1380083 := fastPratt 1380083 2 21 [2, 11, 62731]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_62731 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1403081 : Nat.Prime 1403081 := fastPratt 1403081 3 21 [2, 2, 2, 5, 7, 5011]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_7 (primeCons prime_5011 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1406497 : Nat.Prime 1406497 := fastPratt 1406497 10 21 [2, 2, 2, 2, 2, 3, 7, 7, 13, 23]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_7 (primeCons prime_13 (primeCons prime_23 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1410833 : Nat.Prime 1410833 := fastPratt 1410833 3 21 [2, 2, 2, 2, 88177]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_88177 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1460653 : Nat.Prime 1460653 := fastPratt 1460653 5 21 [2, 2, 3, 121721]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_121721 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1462819 : Nat.Prime 1462819 := fastPratt 1462819 2 21 [2, 3, 7, 29, 1201]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_29 (primeCons prime_1201 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1472111 : Nat.Prime 1472111 := fastPratt 1472111 11 21 [2, 5, 147211]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_147211 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1478861 : Nat.Prime 1478861 := fastPratt 1478861 2 21 [2, 2, 5, 73943]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_73943 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1479341 : Nat.Prime 1479341 := fastPratt 1479341 3 21 [2, 2, 5, 17, 19, 229]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_17 (primeCons prime_19 (primeCons prime_229 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1488563 : Nat.Prime 1488563 := fastPratt 1488563 2 21 [2, 97, 7673]
  (primeCons prime_2 (primeCons prime_97 (primeCons prime_7673 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1489507 : Nat.Prime 1489507 := fastPratt 1489507 2 21 [2, 3, 17, 17, 859]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_17 (primeCons prime_859 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1496641 : Nat.Prime 1496641 := fastPratt 1496641 14 21 [2, 2, 2, 2, 2, 2, 3, 5, 1559]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_1559 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1497799 : Nat.Prime 1497799 := fastPratt 1497799 3 21 [2, 3, 3, 3, 27737]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_27737 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1498921 : Nat.Prime 1498921 := fastPratt 1498921 17 21 [2, 2, 2, 3, 5, 12491]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_12491 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1515169 : Nat.Prime 1515169 := fastPratt 1515169 11 21 [2, 2, 2, 2, 2, 3, 3, 5261]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5261 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1524361 : Nat.Prime 1524361 := fastPratt 1524361 26 21 [2, 2, 2, 3, 5, 12703]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_12703 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1545547 : Nat.Prime 1545547 := fastPratt 1545547 3 21 [2, 3, 257591]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_257591 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1557239 : Nat.Prime 1557239 := fastPratt 1557239 13 21 [2, 23, 97, 349]
  (primeCons prime_2 (primeCons prime_23 (primeCons prime_97 (primeCons prime_349 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1558267 : Nat.Prime 1558267 := fastPratt 1558267 2 21 [2, 3, 19, 13669]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_19 (primeCons prime_13669 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1558981 : Nat.Prime 1558981 := fastPratt 1558981 2 21 [2, 2, 3, 3, 3, 5, 2887]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_5 (primeCons prime_2887 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1560407 : Nat.Prime 1560407 := fastPratt 1560407 5 21 [2, 229, 3407]
  (primeCons prime_2 (primeCons prime_229 (primeCons prime_3407 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1562513 : Nat.Prime 1562513 := fastPratt 1562513 6 21 [2, 2, 2, 2, 7, 7, 1993]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_1993 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1563469 : Nat.Prime 1563469 := fastPratt 1563469 2 21 [2, 2, 3, 113, 1153]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_113 (primeCons prime_1153 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1564117 : Nat.Prime 1564117 := fastPratt 1564117 2 21 [2, 2, 3, 130343]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_130343 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1564487 : Nat.Prime 1564487 := fastPratt 1564487 5 21 [2, 7, 11, 10159]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_11 (primeCons prime_10159 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1573933 : Nat.Prime 1573933 := fastPratt 1573933 5 21 [2, 2, 3, 31, 4231]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_31 (primeCons prime_4231 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1577759 : Nat.Prime 1577759 := fastPratt 1577759 7 21 [2, 7, 13, 8669]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_13 (primeCons prime_8669 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1585489 : Nat.Prime 1585489 := fastPratt 1585489 7 21 [2, 2, 2, 2, 3, 17, 29, 67]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_29 (primeCons prime_67 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1592923 : Nat.Prime 1592923 := fastPratt 1592923 3 21 [2, 3, 19, 89, 157]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_19 (primeCons prime_89 (primeCons prime_157 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1606859 : Nat.Prime 1606859 := fastPratt 1606859 2 21 [2, 11, 73039]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_73039 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1608379 : Nat.Prime 1608379 := fastPratt 1608379 2 21 [2, 3, 268063]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_268063 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1634417 : Nat.Prime 1634417 := fastPratt 1634417 3 21 [2, 2, 2, 2, 7, 14593]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_14593 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1635943 : Nat.Prime 1635943 := fastPratt 1635943 3 21 [2, 3, 7, 11, 3541]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_11 (primeCons prime_3541 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1639229 : Nat.Prime 1639229 := fastPratt 1639229 2 21 [2, 2, 347, 1181]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_347 (primeCons prime_1181 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1643827 : Nat.Prime 1643827 := fastPratt 1643827 3 21 [2, 3, 273971]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_273971 (primeNil)))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
