module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1655F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime539093 : Nat.Prime 539093 := by norm_num

private theorem ecPrime10781861 : Nat.Prime 10781861 := by
  refine fastPratt 10781861 2 24 [2, 2, 5, 539093] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime539093

private theorem ecPrime21563723 : Nat.Prime 21563723 := by
  refine fastPratt 21563723 2 25 [2, 10781861] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime10781861

private theorem ecPrime4271211134772291847591 : Nat.Prime 4271211134772291847591 := by
  refine partialOrder 4271211134772291847591 2446493896183429282114 148142777010 38 [2, 3, 5, 229, 21563723] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime229 | exact ecPrime21563723

public theorem primeLeaf : Nat.Prime 4271211134772291847591 := ecPrime4271211134772291847591

end TailCertificate.DNew.P1655F0

public theorem TailCertificate.DNew.prime_4271211134772291847591 : Nat.Prime 4271211134772291847591 := TailCertificate.DNew.P1655F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4271211134772291847591


namespace TailCertificate.DNew.P1655F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime2161 : Nat.Prime 2161 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime547 : Nat.Prime 547 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime3109 : Nat.Prime 3109 := by norm_num

private theorem ecPrime461 : Nat.Prime 461 := by norm_num

private theorem ecPrime335609 : Nat.Prime 335609 := by norm_num

private theorem ecPrime618862997 : Nat.Prime 618862997 := by
  refine fastPratt 618862997 2 30 [2, 2, 461, 335609] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime461 | exact ecPrime335609

private theorem ecPrime11544270346039 : Nat.Prime 11544270346039 := by
  refine fastPratt 11544270346039 6 44 [2, 3, 3109, 618862997] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3109 | exact ecPrime618862997

private theorem ecPrime77506822702323629243 : Nat.Prime 77506822702323629243 := by
  refine fastPratt 77506822702323629243 2 67 [2, 17, 19, 19, 547, 11544270346039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime19 | exact ecPrime547 | exact ecPrime11544270346039

private theorem ecPrime334984487719442725588247 : Nat.Prime 334984487719442725588247 := by
  refine fastPratt 334984487719442725588247 5 79 [2, 2161, 77506822702323629243] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2161 | exact ecPrime77506822702323629243

public theorem primeLeaf : Nat.Prime 334984487719442725588247 := ecPrime334984487719442725588247

end TailCertificate.DNew.P1655F1

public theorem TailCertificate.DNew.prime_334984487719442725588247 : Nat.Prime 334984487719442725588247 := TailCertificate.DNew.P1655F1.primeLeaf

#print axioms TailCertificate.DNew.prime_334984487719442725588247


namespace TailCertificate.DNew.P1655F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime15737 : Nat.Prime 15737 := by norm_num

private theorem ecPrime17519 : Nat.Prime 17519 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime5483 : Nat.Prime 5483 := by norm_num

private theorem ecPrime500378581 : Nat.Prime 500378581 := by
  refine fastPratt 500378581 2 29 [2, 2, 3, 3, 3, 5, 13, 13, 5483] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime5483

private theorem ecPrime389 : Nat.Prime 389 := by norm_num

private theorem ecPrime3331 : Nat.Prime 3331 := by norm_num

private theorem ecPrime13367 : Nat.Prime 13367 := by norm_num

private theorem ecPrime207844926637 : Nat.Prime 207844926637 := by
  refine fastPratt 207844926637 2 38 [2, 2, 3, 389, 3331, 13367] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime389 | exact ecPrime3331 | exact ecPrime13367

private theorem ecPrime389871999697583945815355449284567179806030687182035272820918511666127 : Nat.Prime 389871999697583945815355449284567179806030687182035272820918511666127 := by
  refine blsCheck 389871999697583945815355449284567179806030687182035272820918511666127 277909339815048576951892378208290372223918793298613948263050344491346 516109557847247683507602842238 235827737865093671702404787309 1463653386 235827737865093671702404787308 99 [2, 3, 3, 15737, 17519, 500378581, 207844926637] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime15737 | exact ecPrime17519 | exact ecPrime500378581 | exact ecPrime207844926637

public theorem primeLeaf : Nat.Prime 389871999697583945815355449284567179806030687182035272820918511666127 := ecPrime389871999697583945815355449284567179806030687182035272820918511666127

end TailCertificate.DNew.P1655F2

public theorem TailCertificate.DNew.prime_389871999697583945815355449284567179806030687182035272820918511666127 : Nat.Prime 389871999697583945815355449284567179806030687182035272820918511666127 := TailCertificate.DNew.P1655F2.primeLeaf

#print axioms TailCertificate.DNew.prime_389871999697583945815355449284567179806030687182035272820918511666127

