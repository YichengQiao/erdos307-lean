import Erdos307.TailAudit.Batch.Core
import Erdos307.TailAudit.Batch.L00B000
import Erdos307.TailAudit.Batch.L00B001
import Erdos307.TailAudit.Batch.L00B002
import Erdos307.TailAudit.Batch.L00B003
import Erdos307.TailAudit.Batch.L00B006
import Erdos307.TailAudit.Batch.L00B007
import Erdos307.TailAudit.Batch.L00B008
import Erdos307.TailAudit.Batch.L00B010
import Erdos307.TailAudit.Batch.L00B012
import Erdos307.TailAudit.Batch.L00B013
import Erdos307.TailAudit.Batch.L00B014
import Erdos307.TailAudit.Batch.L00B016
import Erdos307.TailAudit.Batch.L00B017
import Erdos307.TailAudit.Batch.L00B018
import Erdos307.TailAudit.Batch.L00B028
import Erdos307.TailAudit.Batch.L00B031
import Erdos307.TailAudit.Batch.L00B033
import Erdos307.TailAudit.Batch.L01B004
import Erdos307.TailAudit.Batch.L02B001
import Erdos307.TailAudit.Batch.L02B007
import Erdos307.TailAudit.Batch.L03B000
import Erdos307.TailAudit.Batch.L03B001
import Erdos307.TailAudit.Batch.L03B002
import Erdos307.TailAudit.Batch.L03B003
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
theorem prime_6246898951 : Nat.Prime 6246898951 := fastPratt 6246898951 6 33 [2, 3, 5, 5, 41645993]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_41645993 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7260370123 : Nat.Prime 7260370123 := fastPratt 7260370123 2 33 [2, 3, 1210061687]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_1210061687 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_53206947757 : Nat.Prime 53206947757 := fastPratt 53206947757 5 36 [2, 2, 3, 3, 1477970771]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_1477970771 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_108927333677 : Nat.Prime 108927333677 := fastPratt 108927333677 2 37 [2, 2, 7, 41, 94884437]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_41 (primeCons prime_94884437 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_130315788467 : Nat.Prime 130315788467 := fastPratt 130315788467 2 37 [2, 65157894233]
  (primeCons prime_2 (primeCons prime_65157894233 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_198816303079 : Nat.Prime 198816303079 := fastPratt 198816303079 3 38 [2, 3, 3, 11045350171]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_11045350171 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_325141713707 : Nat.Prime 325141713707 := fastPratt 325141713707 2 39 [2, 19, 8556360887]
  (primeCons prime_2 (primeCons prime_19 (primeCons prime_8556360887 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_388060988111 : Nat.Prime 388060988111 := fastPratt 388060988111 17 39 [2, 5, 38806098811]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_38806098811 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_541651141949 : Nat.Prime 541651141949 := fastPratt 541651141949 2 39 [2, 2, 7, 487, 39722143]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_487 (primeCons prime_39722143 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_982575635351 : Nat.Prime 982575635351 := fastPratt 982575635351 7 40 [2, 5, 5, 173, 113592559]
  (primeCons prime_2 (primeCons prime_5 (primeCons prime_5 (primeCons prime_173 (primeCons prime_113592559 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1471242199853 : Nat.Prime 1471242199853 := fastPratt 1471242199853 2 41 [2, 2, 367810549963]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_367810549963 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_1923891712079 : Nat.Prime 1923891712079 := fastPratt 1923891712079 7 41 [2, 7, 137420836577]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_137420836577 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_2025140094919 : Nat.Prime 2025140094919 := fastPratt 2025140094919 3 41 [2, 3, 3, 112507783051]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_112507783051 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_955849168922377 : Nat.Prime 955849168922377 := fastPratt 955849168922377 5 50 [2, 2, 2, 3, 39827048705099]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_39827048705099 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1022647985258639 : Nat.Prime 1022647985258639 := fastPratt 1022647985258639 11 50 [2, 511323992629319]
  (primeCons prime_2 (primeCons prime_511323992629319 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_1764915184346273 : Nat.Prime 1764915184346273 := fastPratt 1764915184346273 3 51 [2, 2, 2, 2, 2, 7, 23, 3923, 87323207]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_23 (primeCons prime_3923 (primeCons prime_87323207 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2409862251978413 : Nat.Prime 2409862251978413 := fastPratt 2409862251978413 3 52 [2, 2, 7, 11, 7824228090839]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_11 (primeCons prime_7824228090839 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2506736008222843 : Nat.Prime 2506736008222843 := fastPratt 2506736008222843 2 52 [2, 3, 11, 17, 2234167565261]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_11 (primeCons prime_17 (primeCons prime_2234167565261 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3324300557605519 : Nat.Prime 3324300557605519 := fastPratt 3324300557605519 6 52 [2, 3, 17, 32591181937309]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_17 (primeCons prime_32591181937309 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_10848555340944511 : Nat.Prime 10848555340944511 := fastPratt 10848555340944511 11 54 [2, 3, 5, 7, 71, 103, 7064103287]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_7 (primeCons prime_71 (primeCons prime_103 (primeCons prime_7064103287 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_22785209275773229 : Nat.Prime 22785209275773229 := fastPratt 22785209275773229 2 55 [2, 2, 3, 1898767439647769]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_1898767439647769 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_23216137822474087 : Nat.Prime 23216137822474087 := fastPratt 23216137822474087 3 55 [2, 3, 7, 43, 12855004331381]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_43 (primeCons prime_12855004331381 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_42724956280752023 : Nat.Prime 42724956280752023 := fastPratt 42724956280752023 5 56 [2, 21362478140376011]
  (primeCons prime_2 (primeCons prime_21362478140376011 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_49195560016574617 : Nat.Prime 49195560016574617 := fastPratt 49195560016574617 5 56 [2, 2, 2, 3, 10957, 187078123637]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_10957 (primeCons prime_187078123637 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_81659761688759101 : Nat.Prime 81659761688759101 := fastPratt 81659761688759101 2 57 [2, 2, 3, 5, 5, 7, 11, 569, 6212749769]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_7 (primeCons prime_11 (primeCons prime_569 (primeCons prime_6212749769 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_129390952461829087 : Nat.Prime 129390952461829087 := fastPratt 129390952461829087 7 57 [2, 3, 7, 7333, 420119591351]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_7 (primeCons prime_7333 (primeCons prime_420119591351 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_129975790724101757 : Nat.Prime 129975790724101757 := fastPratt 129975790724101757 3 57 [2, 2, 7, 191, 24691, 984311117]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_7 (primeCons prime_191 (primeCons prime_24691 (primeCons prime_984311117 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_159999159848813147 : Nat.Prime 159999159848813147 := fastPratt 159999159848813147 2 58 [2, 79999579924406573]
  (primeCons prime_2 (primeCons prime_79999579924406573 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_184457641069208323 : Nat.Prime 184457641069208323 := fastPratt 184457641069208323 3 58 [2, 3, 3, 10247646726067129]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_10247646726067129 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_301539825943491403 : Nat.Prime 301539825943491403 := fastPratt 301539825943491403 2 59 [2, 3, 3, 113, 148249668605453]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_113 (primeCons prime_148249668605453 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_536567964601173577 : Nat.Prime 536567964601173577 := fastPratt 536567964601173577 5 59 [2, 2, 2, 3, 31, 721193500808029]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_31 (primeCons prime_721193500808029 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_8779452481365144569 : Nat.Prime 8779452481365144569 := fastPratt 8779452481365144569 3 63 [2, 2, 2, 11, 23, 4337674150872107]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_11 (primeCons prime_23 (primeCons prime_4337674150872107 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_14732626672478348251 : Nat.Prime 14732626672478348251 := fastPratt 14732626672478348251 2 64 [2, 3, 5, 5, 5, 1301, 15098771890831]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_5 (primeCons prime_5 (primeCons prime_1301 (primeCons prime_15098771890831 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_26778153867185874073 : Nat.Prime 26778153867185874073 := fastPratt 26778153867185874073 5 65 [2, 2, 2, 3, 24337, 45846094881569]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_24337 (primeCons prime_45846094881569 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_45831066454051334179 : Nat.Prime 45831066454051334179 := fastPratt 45831066454051334179 2 66 [2, 3, 373, 265567, 77112675793]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_373 (primeCons prime_265567 (primeCons prime_77112675793 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_99943402841488620767 : Nat.Prime 99943402841488620767 := fastPratt 99943402841488620767 5 67 [2, 11, 11, 271, 978907, 1556782859]
  (primeCons prime_2 (primeCons prime_11 (primeCons prime_11 (primeCons prime_271 (primeCons prime_978907 (primeCons prime_1556782859 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_128318631483564861761 : Nat.Prime 128318631483564861761 := fastPratt 128318631483564861761 3 67 [2, 2, 2, 2, 2, 2, 5, 19, 439, 48075257569373]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_19 (primeCons prime_439 (primeCons prime_48075257569373 (primeNil))))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_138066952377813955429 : Nat.Prime 138066952377813955429 := fastPratt 138066952377813955429 2 67 [2, 2, 3, 11505579364817829619]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_11505579364817829619 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_197667228504281826877 : Nat.Prime 197667228504281826877 := fastPratt 197667228504281826877 2 68 [2, 2, 3, 16472269042023485573]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_16472269042023485573 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_253230899623006838161 : Nat.Prime 253230899623006838161 := fastPratt 253230899623006838161 7 68 [2, 2, 2, 2, 3, 5, 3242627, 325393191517]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_5 (primeCons prime_3242627 (primeCons prime_325393191517 (primeNil))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_2050815412848161296481 : Nat.Prime 2050815412848161296481 := fastPratt 2050815412848161296481 6 71 [2, 2, 2, 2, 2, 5, 11, 13, 89633540771335721]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_5 (primeCons prime_11 (primeCons prime_13 (primeCons prime_89633540771335721 (primeNil)))))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3652499261402798939827 : Nat.Prime 3652499261402798939827 := fastPratt 3652499261402798939827 2 72 [2, 3, 59, 149, 2749, 25189866537769]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_59 (primeCons prime_149 (primeCons prime_2749 (primeCons prime_25189866537769 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_36240712734403039189417 : Nat.Prime 36240712734403039189417 := fastPratt 36240712734403039189417 7 75 [2, 2, 2, 3, 647, 541579, 4309425645443]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_3 (primeCons prime_647 (primeCons prime_541579 (primeCons prime_4309425645443 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_170274254800887835498553 : Nat.Prime 170274254800887835498553 := fastPratt 170274254800887835498553 3 78 [2, 2, 2, 14629, 1454937579473031611]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_14629 (primeCons prime_1454937579473031611 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_418696850807082463373867 : Nat.Prime 418696850807082463373867 := fastPratt 418696850807082463373867 2 79 [2, 209348425403541231686933]
  (primeCons prime_2 (primeCons prime_209348425403541231686933 (primeNil))) (by decide) (by decide) (by decide +kernel)

theorem prime_6735038937353249384712209 : Nat.Prime 6735038937353249384712209 := fastPratt 6735038937353249384712209 3 83 [2, 2, 2, 2, 36497, 11533548883047321329]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_36497 (primeCons prime_11533548883047321329 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_429977726884563554064832547 : Nat.Prime 429977726884563554064832547 := fastPratt 429977726884563554064832547 2 89 [2, 17, 4373, 28597, 101126992054771049]
  (primeCons prime_2 (primeCons prime_17 (primeCons prime_4373 (primeCons prime_28597 (primeCons prime_101126992054771049 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_573969173215511087054188679 : Nat.Prime 573969173215511087054188679 := fastPratt 573969173215511087054188679 11 89 [2, 68237207, 4205690696100084277]
  (primeCons prime_2 (primeCons prime_68237207 (primeCons prime_4205690696100084277 (primeNil)))) (by decide) (by decide) (by decide +kernel)

theorem prime_871692166015619423396181023 : Nat.Prime 871692166015619423396181023 := fastPratt 871692166015619423396181023 5 90 [2, 7, 2275588563349, 27361592137877]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_2275588563349 (primeCons prime_27361592137877 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_3137287397458764227485592887 : Nat.Prime 3137287397458764227485592887 := fastPratt 3137287397458764227485592887 3 92 [2, 3, 19, 27520064889989159890224499]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_19 (primeCons prime_27520064889989159890224499 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_7585905561753998980908907543 : Nat.Prime 7585905561753998980908907543 := fastPratt 7585905561753998980908907543 3 93 [2, 3, 3, 7, 17, 31, 114242124661215008296571]
  (primeCons prime_2 (primeCons prime_3 (primeCons prime_3 (primeCons prime_7 (primeCons prime_17 (primeCons prime_31 (primeCons prime_114242124661215008296571 (primeNil)))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_30379638355953075155428252493 : Nat.Prime 30379638355953075155428252493 := fastPratt 30379638355953075155428252493 2 95 [2, 2, 13, 4177, 139866845711649302754223]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_13 (primeCons prime_4177 (primeCons prime_139866845711649302754223 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_32662300335389095301504989787 : Nat.Prime 32662300335389095301504989787 := fastPratt 32662300335389095301504989787 2 95 [2, 7, 89, 26213724185705533949843491]
  (primeCons prime_2 (primeCons prime_7 (primeCons prime_89 (primeCons prime_26213724185705533949843491 (primeNil))))) (by decide) (by decide) (by decide +kernel)

theorem prime_192482650138881714591235220213 : Nat.Prime 192482650138881714591235220213 := fastPratt 192482650138881714591235220213 2 98 [2, 2, 17, 13709, 25703183777, 8033225883713]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_17 (primeCons prime_13709 (primeCons prime_25703183777 (primeCons prime_8033225883713 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

theorem prime_621820414802421977619169095479 : Nat.Prime 621820414802421977619169095479 := fastPratt 621820414802421977619169095479 13 99 [2, 31, 103, 587, 165881502606164671766329]
  (primeCons prime_2 (primeCons prime_31 (primeCons prime_103 (primeCons prime_587 (primeCons prime_165881502606164671766329 (primeNil)))))) (by decide) (by decide) (by decide +kernel)

theorem prime_1044427764227524776123646027793 : Nat.Prime 1044427764227524776123646027793 := fastPratt 1044427764227524776123646027793 3 100 [2, 2, 2, 2, 47, 1388866707749368053355912271]
  (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_2 (primeCons prime_47 (primeCons prime_1388866707749368053355912271 (primeNil))))))) (by decide) (by decide) (by decide +kernel)

end Batch
end TailCertificate
