import Erdos307.TailAudit.Batch.L00B024
import Erdos307.TailAudit.Batch.L00B025
import Erdos307.TailAudit.Batch.L00B026
import Erdos307.TailAudit.Batch.L00B027
import Erdos307.TailAudit.Batch.L00B028
import Erdos307.TailAudit.Batch.L00B029
import Erdos307.TailAudit.Batch.L00B030
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S007 : List Nat := [109519, 109903, 110501, 112429, 112787, 114451, 116819, 117809, 120397, 125669, 134593, 141023, 145633, 146581, 153287, 155717, 156707, 161641, 161879, 165211, 177893, 178819, 188369, 190097, 191519, 192497, 200407, 201797, 210187, 210601, 211007, 214237, 217333, 221261, 228131, 230291, 240473, 245521, 246811, 247633, 272053, 280967, 290623, 297833, 298733, 299329, 302227, 303827, 306091, 309469, 326707, 329431, 333491, 335281, 337721, 357587, 360071, 363773, 366343, 375407, 379837, 384851, 388901, 389357]
theorem S007_ok : PrimeList S007 := primeCons prime_109519 (primeCons prime_109903 (primeCons prime_110501 (primeCons prime_112429 (primeCons prime_112787 (primeCons prime_114451 (primeCons prime_116819 (primeCons prime_117809 (primeCons prime_120397 (primeCons prime_125669 (primeCons prime_134593 (primeCons prime_141023 (primeCons prime_145633 (primeCons prime_146581 (primeCons prime_153287 (primeCons prime_155717 (primeCons prime_156707 (primeCons prime_161641 (primeCons prime_161879 (primeCons prime_165211 (primeCons prime_177893 (primeCons prime_178819 (primeCons prime_188369 (primeCons prime_190097 (primeCons prime_191519 (primeCons prime_192497 (primeCons prime_200407 (primeCons prime_201797 (primeCons prime_210187 (primeCons prime_210601 (primeCons prime_211007 (primeCons prime_214237 (primeCons prime_217333 (primeCons prime_221261 (primeCons prime_228131 (primeCons prime_230291 (primeCons prime_240473 (primeCons prime_245521 (primeCons prime_246811 (primeCons prime_247633 (primeCons prime_272053 (primeCons prime_280967 (primeCons prime_290623 (primeCons prime_297833 (primeCons prime_298733 (primeCons prime_299329 (primeCons prime_302227 (primeCons prime_303827 (primeCons prime_306091 (primeCons prime_309469 (primeCons prime_326707 (primeCons prime_329431 (primeCons prime_333491 (primeCons prime_335281 (primeCons prime_337721 (primeCons prime_357587 (primeCons prime_360071 (primeCons prime_363773 (primeCons prime_366343 (primeCons prime_375407 (primeCons prime_379837 (primeCons prime_384851 (primeCons prime_388901 (primeCons prime_389357 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
