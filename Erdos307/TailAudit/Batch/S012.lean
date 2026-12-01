import Erdos307.TailAudit.Batch.L01B011
import Erdos307.TailAudit.Batch.L01B012
import Erdos307.TailAudit.Batch.L01B013
import Erdos307.TailAudit.Batch.L02B001
import Erdos307.TailAudit.Batch.L02B002
import Erdos307.TailAudit.Batch.L03B000
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S012 : List Nat := [61626469, 63645961, 64108519, 65607691, 66054449, 66448727, 66610543, 68667559, 71031841, 71957713, 72391271, 72513299, 74190031, 74733091, 76043701, 78959711, 83629769, 88777981, 92512811, 94695983, 100207637, 100486049, 115230287, 116928107, 118223977, 133239737, 134707513, 136164349, 139657237, 152577143, 154171799, 160068761, 162485177, 165856333, 166460809, 166836899, 170118329, 170439007, 173355041, 174960761, 176129311, 186530177, 186661967, 198279577, 203163703, 206614297, 208421797, 208757027, 220338869, 222641123, 225154309, 241379711, 247244171, 257157499, 268106287, 268766117, 269821273, 271628821, 274968457, 277341641, 280998503, 281741903, 299591983, 325603037]
theorem S012_ok : PrimeList S012 := primeCons prime_61626469 (primeCons prime_63645961 (primeCons prime_64108519 (primeCons prime_65607691 (primeCons prime_66054449 (primeCons prime_66448727 (primeCons prime_66610543 (primeCons prime_68667559 (primeCons prime_71031841 (primeCons prime_71957713 (primeCons prime_72391271 (primeCons prime_72513299 (primeCons prime_74190031 (primeCons prime_74733091 (primeCons prime_76043701 (primeCons prime_78959711 (primeCons prime_83629769 (primeCons prime_88777981 (primeCons prime_92512811 (primeCons prime_94695983 (primeCons prime_100207637 (primeCons prime_100486049 (primeCons prime_115230287 (primeCons prime_116928107 (primeCons prime_118223977 (primeCons prime_133239737 (primeCons prime_134707513 (primeCons prime_136164349 (primeCons prime_139657237 (primeCons prime_152577143 (primeCons prime_154171799 (primeCons prime_160068761 (primeCons prime_162485177 (primeCons prime_165856333 (primeCons prime_166460809 (primeCons prime_166836899 (primeCons prime_170118329 (primeCons prime_170439007 (primeCons prime_173355041 (primeCons prime_174960761 (primeCons prime_176129311 (primeCons prime_186530177 (primeCons prime_186661967 (primeCons prime_198279577 (primeCons prime_203163703 (primeCons prime_206614297 (primeCons prime_208421797 (primeCons prime_208757027 (primeCons prime_220338869 (primeCons prime_222641123 (primeCons prime_225154309 (primeCons prime_241379711 (primeCons prime_247244171 (primeCons prime_257157499 (primeCons prime_268106287 (primeCons prime_268766117 (primeCons prime_269821273 (primeCons prime_271628821 (primeCons prime_274968457 (primeCons prime_277341641 (primeCons prime_280998503 (primeCons prime_281741903 (primeCons prime_299591983 (primeCons prime_325603037 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
