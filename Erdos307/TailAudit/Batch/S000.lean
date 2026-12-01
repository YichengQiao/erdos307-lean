import Erdos307.TailAudit.Batch.L00B000
import Erdos307.TailAudit.Batch.L00B001
import Erdos307.TailAudit.Batch.L00B002
namespace TailCertificate
namespace Batch
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
def S000 : List Nat := [223, 229, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 347, 349, 353, 367, 379, 383, 397, 401, 409, 419, 421, 433, 439, 449, 461, 463, 479, 487, 509, 521, 523, 547, 557, 563, 569, 577, 587, 593, 599, 601, 607, 613, 619, 641, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 733, 743, 757, 761, 769]
theorem S000_ok : PrimeList S000 := primeCons prime_223 (primeCons prime_229 (primeCons prime_257 (primeCons prime_263 (primeCons prime_269 (primeCons prime_271 (primeCons prime_277 (primeCons prime_281 (primeCons prime_283 (primeCons prime_293 (primeCons prime_307 (primeCons prime_311 (primeCons prime_317 (primeCons prime_331 (primeCons prime_347 (primeCons prime_349 (primeCons prime_353 (primeCons prime_367 (primeCons prime_379 (primeCons prime_383 (primeCons prime_397 (primeCons prime_401 (primeCons prime_409 (primeCons prime_419 (primeCons prime_421 (primeCons prime_433 (primeCons prime_439 (primeCons prime_449 (primeCons prime_461 (primeCons prime_463 (primeCons prime_479 (primeCons prime_487 (primeCons prime_509 (primeCons prime_521 (primeCons prime_523 (primeCons prime_547 (primeCons prime_557 (primeCons prime_563 (primeCons prime_569 (primeCons prime_577 (primeCons prime_587 (primeCons prime_593 (primeCons prime_599 (primeCons prime_601 (primeCons prime_607 (primeCons prime_613 (primeCons prime_619 (primeCons prime_641 (primeCons prime_647 (primeCons prime_653 (primeCons prime_659 (primeCons prime_661 (primeCons prime_673 (primeCons prime_677 (primeCons prime_683 (primeCons prime_691 (primeCons prime_701 (primeCons prime_709 (primeCons prime_719 (primeCons prime_733 (primeCons prime_743 (primeCons prime_757 (primeCons prime_761 (primeCons prime_769 (primeNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Batch
end TailCertificate
