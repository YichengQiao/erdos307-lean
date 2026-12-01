module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2623F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime634573 : Nat.Prime 634573 := by norm_num

private theorem ecPrime4610807419 : Nat.Prime 4610807419 := by
  refine fastPratt 4610807419 2 33 [2, 3, 7, 173, 634573] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime173 | exact ecPrime634573

private theorem ecPrime9406047134761 : Nat.Prime 9406047134761 := by
  refine fastPratt 9406047134761 11 44 [2, 2, 2, 3, 5, 17, 4610807419] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime4610807419

public theorem primeLeaf : Nat.Prime 9406047134761 := ecPrime9406047134761

end TailCertificate.DNew.P2623F0

public theorem TailCertificate.DNew.prime_9406047134761 : Nat.Prime 9406047134761 := TailCertificate.DNew.P2623F0.primeLeaf

#print axioms TailCertificate.DNew.prime_9406047134761


namespace TailCertificate.DNew.P2623F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime26893 : Nat.Prime 26893 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime7433 : Nat.Prime 7433 := by norm_num

private theorem ecPrime150622313 : Nat.Prime 150622313 := by
  refine fastPratt 150622313 3 28 [2, 2, 2, 17, 149, 7433] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime149 | exact ecPrime7433

private theorem ecPrime8101371727019 : Nat.Prime 8101371727019 := by
  refine fastPratt 8101371727019 2 43 [2, 26893, 150622313] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime26893 | exact ecPrime150622313

private theorem ecPrime64810973816153 : Nat.Prime 64810973816153 := by
  refine fastPratt 64810973816153 3 46 [2, 2, 2, 8101371727019] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime8101371727019

private theorem ecPrime1067508270111466350974349867330570527 : Nat.Prime 1067508270111466350974349867330570527 := by
  refine blsCheck 1067508270111466350974349867330570527 647241379995269843857052672585435256 2462817005013814 1692728960770751 175997 1692728960770750 52 [2, 19, 64810973816153] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime64810973816153

public theorem primeLeaf : Nat.Prime 1067508270111466350974349867330570527 := ecPrime1067508270111466350974349867330570527

end TailCertificate.DNew.P2623F1

public theorem TailCertificate.DNew.prime_1067508270111466350974349867330570527 : Nat.Prime 1067508270111466350974349867330570527 := TailCertificate.DNew.P2623F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1067508270111466350974349867330570527


namespace TailCertificate.DNew.P2623F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime12227 : Nat.Prime 12227 := by norm_num

private theorem ecPrime316997203 : Nat.Prime 316997203 := by
  refine fastPratt 316997203 14 29 [2, 3, 29, 149, 12227] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime149 | exact ecPrime12227

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime1931 : Nat.Prime 1931 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime4253 : Nat.Prime 4253 := by norm_num

private theorem ecPrime2704909 : Nat.Prime 2704909 := by
  refine fastPratt 2704909 2 22 [2, 2, 3, 53, 4253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime53 | exact ecPrime4253

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime563 : Nat.Prime 563 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime719 : Nat.Prime 719 := by norm_num

private theorem ecPrime43991 : Nat.Prime 43991 := by norm_num

private theorem ecPrime64334461987 : Nat.Prime 64334461987 := by
  refine fastPratt 64334461987 3 36 [2, 3, 3, 113, 719, 43991] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime113 | exact ecPrime719 | exact ecPrime43991

private theorem ecPrime72440604197363 : Nat.Prime 72440604197363 := by
  refine fastPratt 72440604197363 2 47 [2, 563, 64334461987] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime563 | exact ecPrime64334461987

private theorem ecPrime57431554602258305435774405090791 : Nat.Prime 57431554602258305435774405090791 := by
  refine partialOrder 57431554602258305435774405090791 24331750631567497004918559711817 23905399385129790 55 [2, 3, 5, 11, 72440604197363] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime72440604197363

private theorem ecPrime7979655059546973473857367392124683123 : Nat.Prime 7979655059546973473857367392124683123 := by
  refine fastPratt 7979655059546973473857367392124683123 12 123 [2, 3, 3, 3, 31, 83, 57431554602258305435774405090791] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime83 | exact ecPrime57431554602258305435774405090791

private theorem ecPrime2127221425410758955759617876849264910978779819283047 : Nat.Prime 2127221425410758955759617876849264910978779819283047 := by
  refine fastPratt 2127221425410758955759617876849264910978779819283047 5 171 [2, 13, 13, 151, 1931, 2704909, 7979655059546973473857367392124683123] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime151 | exact ecPrime1931 | exact ecPrime2704909 | exact ecPrime7979655059546973473857367392124683123

private theorem ecPrime12137818356303906871493992931580277728953709511180284557715739 : Nat.Prime 12137818356303906871493992931580277728953709511180284557715739 := by
  refine fastPratt 12137818356303906871493992931580277728953709511180284557715739 2 203 [2, 3, 3, 316997203, 2127221425410758955759617876849264910978779819283047] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime316997203 | exact ecPrime2127221425410758955759617876849264910978779819283047

public theorem primeLeaf : Nat.Prime 12137818356303906871493992931580277728953709511180284557715739 := ecPrime12137818356303906871493992931580277728953709511180284557715739

end TailCertificate.DNew.P2623F2

public theorem TailCertificate.DNew.prime_12137818356303906871493992931580277728953709511180284557715739 : Nat.Prime 12137818356303906871493992931580277728953709511180284557715739 := TailCertificate.DNew.P2623F2.primeLeaf

#print axioms TailCertificate.DNew.prime_12137818356303906871493992931580277728953709511180284557715739

