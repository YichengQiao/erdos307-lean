import Erdos307.TailAudit.Batch.Core
import Erdos307.TailAudit.Batch.L00B000
import Erdos307.TailAudit.Batch.L00B001
import Erdos307.TailAudit.Batch.L00B002
import Erdos307.TailAudit.Batch.L00B003
import Erdos307.TailAudit.Batch.L00B004
import Erdos307.TailAudit.Batch.L00B007
import Erdos307.TailAudit.Batch.L00B008
import Erdos307.TailAudit.Batch.L00B009
import Erdos307.TailAudit.Batch.L00B011
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B015
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B019
import Erdos307.TailAudit.Batch.L00B020
import Erdos307.TailAudit.Batch.L00B021
import Erdos307.TailAudit.Batch.L00B022
import Erdos307.TailAudit.Batch.L00B024
import Erdos307.TailAudit.Batch.L00B026
import Erdos307.TailAudit.Batch.L00B028
import Erdos307.TailAudit.Batch.L00B029
import Erdos307.TailAudit.Batch.L00B030
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_1650301 : Nat.Prime 1650301 := fastPratt 1650301 2 21 [2, 2, 3, 5, 5, 5501]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5501 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1650743 : Nat.Prime 1650743 := fastPratt 1650743 5 21 [2, 41, 41, 491]
  (primeCons prime_2 (primeCons prime_41 (primeCons prime_41 (primeCons prime_491 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1651471 : Nat.Prime 1651471 := fastPratt 1651471 3 21 [2, 3, 5, 55049]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_55049 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1653739 : Nat.Prime 1653739 := fastPratt 1653739 2 21 [2, 3, 275623]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_275623 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1654313 : Nat.Prime 1654313 := fastPratt 1654313 3 21 [2, 2, 2, 11, 11, 1709]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_11 (primeCons prime_1709 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1655089 : Nat.Prime 1655089 := fastPratt 1655089 11 21 [2, 2, 2, 2, 3, 29, 29, 41]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_29 (primeCons prime_29 (primeCons prime_41 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1663091 : Nat.Prime 1663091 := fastPratt 1663091 2 21 [2, 5, 11, 13, 1163]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_13 (primeCons prime_1163 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1671139 : Nat.Prime 1671139 := fastPratt 1671139 2 21 [2, 3, 3, 3, 7, 4421]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_4421 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1682663 : Nat.Prime 1682663 := fastPratt 1682663 5 21 [2, 241, 3491]
  (primeCons prime_2 (primeCons prime_241 (primeCons prime_3491 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1687627 : Nat.Prime 1687627 := fastPratt 1687627 2 21 [2, 3, 3, 29, 53, 61]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_29 (primeCons prime_53 (primeCons prime_61 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1694851 : Nat.Prime 1694851 := fastPratt 1694851 2 21 [2, 3, 5, 5, 11299]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_11299 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1701509 : Nat.Prime 1701509 := fastPratt 1701509 2 21 [2, 2, 425377]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_425377 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1701613 : Nat.Prime 1701613 := fastPratt 1701613 6 21 [2, 2, 3, 3, 11, 4297]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_11 (primeCons prime_4297 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1714441 : Nat.Prime 1714441 := fastPratt 1714441 38 21 [2, 2, 2, 3, 5, 7, 13, 157]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_13 (primeCons prime_157 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1720867 : Nat.Prime 1720867 := fastPratt 1720867 5 21 [2, 3, 7, 40973]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_40973 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1721893 : Nat.Prime 1721893 := fastPratt 1721893 2 21 [2, 2, 3, 43, 47, 71]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_43 (primeCons prime_47 (primeCons prime_71 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1727683 : Nat.Prime 1727683 := fastPratt 1727683 3 21 [2, 3, 11, 26177]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_11 (primeCons prime_26177 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1736131 : Nat.Prime 1736131 := fastPratt 1736131 10 21 [2, 3, 5, 11, 5261]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_11 (primeCons prime_5261 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1741699 : Nat.Prime 1741699 := fastPratt 1741699 7 21 [2, 3, 3, 7, 23, 601]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_23 (primeCons prime_601 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1746859 : Nat.Prime 1746859 := fastPratt 1746859 2 21 [2, 3, 291143]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_291143 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1751579 : Nat.Prime 1751579 := fastPratt 1751579 2 21 [2, 17, 51517]
  (primeCons prime_2 (primeCons prime_17 (primeCons prime_51517 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1757531 : Nat.Prime 1757531 := fastPratt 1757531 2 21 [2, 5, 175753]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_175753 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1759489 : Nat.Prime 1759489 := fastPratt 1759489 11 21 [2, 2, 2, 2, 2, 2, 2, 2, 3, 29, 79]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_29 (primeCons prime_79 (primeNil)))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1777267 : Nat.Prime 1777267 := fastPratt 1777267 2 21 [2, 3, 3, 98737]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_98737 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1778683 : Nat.Prime 1778683 := fastPratt 1778683 2 21 [2, 3, 23, 12889]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_23 (primeCons prime_12889 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1786201 : Nat.Prime 1786201 := fastPratt 1786201 17 21 [2, 2, 2, 3, 5, 5, 13, 229]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_13 (primeCons prime_229 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1792319 : Nat.Prime 1792319 := fastPratt 1792319 7 21 [2, 11, 257, 317]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_257 (primeCons prime_317 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1798409 : Nat.Prime 1798409 := fastPratt 1798409 3 21 [2, 2, 2, 47, 4783]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_47 (primeCons prime_4783 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1812907 : Nat.Prime 1812907 := fastPratt 1812907 3 21 [2, 3, 3, 23, 29, 151]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_23 (primeCons prime_29 (primeCons prime_151 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1813003 : Nat.Prime 1813003 := fastPratt 1813003 3 21 [2, 3, 302167]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_302167 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1827809 : Nat.Prime 1827809 := fastPratt 1827809 3 21 [2, 2, 2, 2, 2, 57119]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_57119 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1829879 : Nat.Prime 1829879 := fastPratt 1829879 7 21 [2, 53, 61, 283]
  (primeCons prime_2 (primeCons prime_53 (primeCons prime_61 (primeCons prime_283 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1834099 : Nat.Prime 1834099 := fastPratt 1834099 2 21 [2, 3, 7, 43669]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_43669 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1847827 : Nat.Prime 1847827 := fastPratt 1847827 2 21 [2, 3, 3, 3, 19, 1801]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_19 (primeCons prime_1801 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1858553 : Nat.Prime 1858553 := fastPratt 1858553 3 21 [2, 2, 2, 29, 8011]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_29 (primeCons prime_8011 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1867423 : Nat.Prime 1867423 := fastPratt 1867423 3 21 [2, 3, 311237]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_311237 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1894213 : Nat.Prime 1894213 := fastPratt 1894213 5 21 [2, 2, 3, 3, 3, 17539]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_17539 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1899473 : Nat.Prime 1899473 := fastPratt 1899473 3 21 [2, 2, 2, 2, 118717]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_118717 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1908617 : Nat.Prime 1908617 := fastPratt 1908617 3 21 [2, 2, 2, 227, 1051]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_227 (primeCons prime_1051 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1922749 : Nat.Prime 1922749 := fastPratt 1922749 2 21 [2, 2, 3, 163, 983]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_163 (primeCons prime_983 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1927033 : Nat.Prime 1927033 := fastPratt 1927033 7 21 [2, 2, 2, 3, 23, 3491]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_23 (primeCons prime_3491 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1928653 : Nat.Prime 1928653 := fastPratt 1928653 5 21 [2, 2, 3, 11, 19, 769]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_11 (primeCons prime_19 (primeCons prime_769 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1972781 : Nat.Prime 1972781 := fastPratt 1972781 3 21 [2, 2, 5, 98639]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_98639 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1976759 : Nat.Prime 1976759 := fastPratt 1976759 7 21 [2, 7, 7, 23, 877]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_23 (primeCons prime_877 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1979189 : Nat.Prime 1979189 := fastPratt 1979189 2 21 [2, 2, 97, 5101]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_97 (primeCons prime_5101 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1982033 : Nat.Prime 1982033 := fastPratt 1982033 3 21 [2, 2, 2, 2, 13, 13, 733]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_13 (primeCons prime_13 (primeCons prime_733 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1987067 : Nat.Prime 1987067 := fastPratt 1987067 2 21 [2, 47, 21139]
  (primeCons prime_2 (primeCons prime_47 (primeCons prime_21139 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_2016407 : Nat.Prime 2016407 := fastPratt 2016407 5 21 [2, 7, 73, 1973]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_73 (primeCons prime_1973 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2020423 : Nat.Prime 2020423 := fastPratt 2020423 3 21 [2, 3, 19, 37, 479]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_19 (primeCons prime_37 (primeCons prime_479 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2057791 : Nat.Prime 2057791 := fastPratt 2057791 3 21 [2, 3, 5, 7, 41, 239]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_41 (primeCons prime_239 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2079247 : Nat.Prime 2079247 := fastPratt 2079247 5 21 [2, 3, 13, 19, 23, 61]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_13 (primeCons prime_19 (primeCons prime_23 (primeCons prime_61 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2087983 : Nat.Prime 2087983 := fastPratt 2087983 3 21 [2, 3, 3, 13, 8923]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_13 (primeCons prime_8923 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2101357 : Nat.Prime 2101357 := fastPratt 2101357 2 22 [2, 2, 3, 3, 3, 19457]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_3 (primeCons prime_19457 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2105897 : Nat.Prime 2105897 := fastPratt 2105897 5 22 [2, 2, 2, 13, 20249]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_13 (primeCons prime_20249 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2113469 : Nat.Prime 2113469 := fastPratt 2113469 2 22 [2, 2, 7, 7, 41, 263]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_7 (primeCons prime_41 (primeCons prime_263 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2116427 : Nat.Prime 2116427 := fastPratt 2116427 2 22 [2, 13, 81401]
  (primeCons prime_2 (primeCons prime_13 (primeCons prime_81401 (primeNil)))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
