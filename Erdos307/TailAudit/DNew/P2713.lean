module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2713F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime1367 : Nat.Prime 1367 := by norm_num

private theorem ecPrime4027 : Nat.Prime 4027 := by norm_num

private theorem ecPrime11009819 : Nat.Prime 11009819 := by
  refine fastPratt 11009819 2 24 [2, 1367, 4027] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1367 | exact ecPrime4027

private theorem ecPrime32831280259 : Nat.Prime 32831280259 := by
  refine fastPratt 32831280259 2 35 [2, 3, 7, 71, 11009819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime71 | exact ecPrime11009819

public theorem primeLeaf : Nat.Prime 32831280259 := ecPrime32831280259

end TailCertificate.DNew.P2713F0

public theorem TailCertificate.DNew.prime_32831280259 : Nat.Prime 32831280259 := TailCertificate.DNew.P2713F0.primeLeaf

#print axioms TailCertificate.DNew.prime_32831280259


namespace TailCertificate.DNew.P2713F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime106591 : Nat.Prime 106591 := by norm_num

private theorem ecPrime14709559 : Nat.Prime 14709559 := by
  refine fastPratt 14709559 3 24 [2, 3, 23, 106591] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime106591

private theorem ecPrime706058833 : Nat.Prime 706058833 := by
  refine fastPratt 706058833 5 30 [2, 2, 2, 2, 3, 14709559] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime14709559

private theorem ecPrime2824235333 : Nat.Prime 2824235333 := by
  refine fastPratt 2824235333 2 32 [2, 2, 706058833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime706058833

private theorem ecPrime381175745953679 : Nat.Prime 381175745953679 := by
  refine fastPratt 381175745953679 17 49 [2, 13, 29, 179, 2824235333] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime29 | exact ecPrime179 | exact ecPrime2824235333

public theorem primeLeaf : Nat.Prime 381175745953679 := ecPrime381175745953679

end TailCertificate.DNew.P2713F1

public theorem TailCertificate.DNew.prime_381175745953679 : Nat.Prime 381175745953679 := TailCertificate.DNew.P2713F1.primeLeaf

#print axioms TailCertificate.DNew.prime_381175745953679


namespace TailCertificate.DNew.P2713F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime2357 : Nat.Prime 2357 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime1109851 : Nat.Prime 1109851 := by
  refine fastPratt 1109851 2 21 [2, 3, 5, 5, 7, 7, 151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime151

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime7591 : Nat.Prime 7591 := by norm_num

private theorem ecPrime12101 : Nat.Prime 12101 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime260329 : Nat.Prime 260329 := by norm_num

private theorem ecPrime23429611 : Nat.Prime 23429611 := by
  refine fastPratt 23429611 3 25 [2, 3, 3, 5, 260329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime260329

private theorem ecPrime1741 : Nat.Prime 1741 := by norm_num

private theorem ecPrime24121 : Nat.Prime 24121 := by norm_num

private theorem ecPrime755903899 : Nat.Prime 755903899 := by
  refine fastPratt 755903899 3 30 [2, 3, 3, 1741, 24121] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1741 | exact ecPrime24121

private theorem ecPrime1664790224853609167 : Nat.Prime 1664790224853609167 := by
  refine fastPratt 1664790224853609167 5 61 [2, 47, 23429611, 755903899] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime23429611 | exact ecPrime755903899

private theorem ecPrime7615046821140432272289727 : Nat.Prime 7615046821140432272289727 := by
  refine fastPratt 7615046821140432272289727 5 83 [2, 3, 3, 3, 7, 12101, 1664790224853609167] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime12101 | exact ecPrime1664790224853609167

private theorem ecPrime30460187284561729089158909 : Nat.Prime 30460187284561729089158909 := by
  refine fastPratt 30460187284561729089158909 2 85 [2, 2, 7615046821140432272289727] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7615046821140432272289727

private theorem ecPrime60920374569123458178317819 : Nat.Prime 60920374569123458178317819 := by
  refine fastPratt 60920374569123458178317819 2 86 [2, 30460187284561729089158909] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime30460187284561729089158909

private theorem ecPrime26939362101636508827275441796945367 : Nat.Prime 26939362101636508827275441796945367 := by
  refine fastPratt 26939362101636508827275441796945367 5 115 [2, 3, 7, 19, 73, 7591, 60920374569123458178317819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime73 | exact ecPrime7591 | exact ecPrime60920374569123458178317819

private theorem ecPrime140942367940507977838182685531726521373634339 : Nat.Prime 140942367940507977838182685531726521373634339 := by
  refine fastPratt 140942367940507977838182685531726521373634339 2 147 [2, 2357, 1109851, 26939362101636508827275441796945367] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2357 | exact ecPrime1109851 | exact ecPrime26939362101636508827275441796945367

public theorem primeLeaf : Nat.Prime 140942367940507977838182685531726521373634339 := ecPrime140942367940507977838182685531726521373634339

end TailCertificate.DNew.P2713F2

public theorem TailCertificate.DNew.prime_140942367940507977838182685531726521373634339 : Nat.Prime 140942367940507977838182685531726521373634339 := TailCertificate.DNew.P2713F2.primeLeaf

#print axioms TailCertificate.DNew.prime_140942367940507977838182685531726521373634339


namespace TailCertificate.DNew.P2713F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime93047 : Nat.Prime 93047 := by norm_num

private theorem ecPrime1674847 : Nat.Prime 1674847 := by
  refine fastPratt 1674847 3 21 [2, 3, 3, 93047] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime93047

private theorem ecPrime17123635729 : Nat.Prime 17123635729 := by
  refine fastPratt 17123635729 11 34 [2, 2, 2, 2, 3, 3, 71, 1674847] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime1674847

private theorem ecPrime20205890160221 : Nat.Prime 20205890160221 := by
  refine fastPratt 20205890160221 2 45 [2, 2, 5, 59, 17123635729] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime59 | exact ecPrime17123635729

private theorem ecPrime59566964192331509 : Nat.Prime 59566964192331509 := by
  refine fastPratt 59566964192331509 10 56 [2, 2, 11, 67, 20205890160221] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime67 | exact ecPrime20205890160221

private theorem ecPrime355726873144533742226629641987586394760335161 : Nat.Prime 355726873144533742226629641987586394760335161 := by
  refine blsCheck 355726873144533742226629641987586394760335161 306104340338783995478884000463434424955095998 621879106167940953960 512437049071267110731 919 512437049071267110730 70 [2, 2, 2, 3, 3, 5, 29, 59566964192331509] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime29 | exact ecPrime59566964192331509

public theorem primeLeaf : Nat.Prime 355726873144533742226629641987586394760335161 := ecPrime355726873144533742226629641987586394760335161

end TailCertificate.DNew.P2713F3

public theorem TailCertificate.DNew.prime_355726873144533742226629641987586394760335161 : Nat.Prime 355726873144533742226629641987586394760335161 := TailCertificate.DNew.P2713F3.primeLeaf

#print axioms TailCertificate.DNew.prime_355726873144533742226629641987586394760335161

