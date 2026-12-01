module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1376F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime453961 : Nat.Prime 453961 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime6653 : Nat.Prime 6653 := by norm_num

private theorem ecPrime234343 : Nat.Prime 234343 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime27983 : Nat.Prime 27983 := by norm_num

private theorem ecPrime1846879 : Nat.Prime 1846879 := by
  refine fastPratt 1846879 11 21 [2, 3, 11, 27983] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime27983

private theorem ecPrime51829910280927739 : Nat.Prime 51829910280927739 := by
  refine fastPratt 51829910280927739 7 56 [2, 3, 3, 6653, 234343, 1846879] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime6653 | exact ecPrime234343 | exact ecPrime1846879

private theorem ecPrime1762216949551543127 : Nat.Prime 1762216949551543127 := by
  refine fastPratt 1762216949551543127 5 61 [2, 17, 51829910280927739] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime51829910280927739

private theorem ecPrime4799866611812208416856283 : Nat.Prime 4799866611812208416856283 := by
  refine fastPratt 4799866611812208416856283 3 82 [2, 3, 453961, 1762216949551543127] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime453961 | exact ecPrime1762216949551543127

public theorem primeLeaf : Nat.Prime 4799866611812208416856283 := ecPrime4799866611812208416856283

end TailCertificate.DNew.P1376F0

public theorem TailCertificate.DNew.prime_4799866611812208416856283 : Nat.Prime 4799866611812208416856283 := TailCertificate.DNew.P1376F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4799866611812208416856283


namespace TailCertificate.DNew.P1376F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime389 : Nat.Prime 389 := by norm_num

private theorem ecPrime619 : Nat.Prime 619 := by norm_num

private theorem ecPrime18781699 : Nat.Prime 18781699 := by
  refine fastPratt 18781699 2 25 [2, 3, 13, 389, 619] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime389 | exact ecPrime619

private theorem ecPrime44024302457 : Nat.Prime 44024302457 := by
  refine fastPratt 44024302457 3 36 [2, 2, 2, 293, 18781699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime293 | exact ecPrime18781699

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime631619 : Nat.Prime 631619 := by norm_num

private theorem ecPrime857 : Nat.Prime 857 := by norm_num

private theorem ecPrime4581523 : Nat.Prime 4581523 := by
  refine fastPratt 4581523 5 23 [2, 3, 3, 3, 3, 3, 11, 857] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime857

private theorem ecPrime643 : Nat.Prime 643 := by norm_num

private theorem ecPrime811 : Nat.Prime 811 := by norm_num

private theorem ecPrime272208907 : Nat.Prime 272208907 := by
  refine fastPratt 272208907 2 29 [2, 3, 3, 29, 643, 811] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime643 | exact ecPrime811

private theorem ecPrime20724595135639181436564810814159758733570851122121405823521306401777 : Nat.Prime 20724595135639181436564810814159758733570851122121405823521306401777 := by
  refine blsCheck 20724595135639181436564810814159758733570851122121405823521306401777 9768659643908621699056155350909889324715109003979286497915436131684 57988196850183757852813744 49760786338485601797243293 6163208302153619 49760786338485601797243292 86 [2, 2, 2, 2, 43, 107, 631619, 4581523, 272208907] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime107 | exact ecPrime631619 | exact ecPrime4581523 | exact ecPrime272208907

private theorem ecPrime12812068735795543296335863109729443078395976420948301486480361944446639314540322851821 : Nat.Prime 12812068735795543296335863109729443078395976420948301486480361944446639314540322851821 := by
  refine fastPratt 12812068735795543296335863109729443078395976420948301486480361944446639314540322851821 2 283 [2, 2, 5, 11, 29, 31, 71, 44024302457, 20724595135639181436564810814159758733570851122121405823521306401777] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime29 | exact ecPrime31 | exact ecPrime71 | exact ecPrime44024302457 | exact ecPrime20724595135639181436564810814159758733570851122121405823521306401777

public theorem primeLeaf : Nat.Prime 12812068735795543296335863109729443078395976420948301486480361944446639314540322851821 := ecPrime12812068735795543296335863109729443078395976420948301486480361944446639314540322851821

end TailCertificate.DNew.P1376F1

public theorem TailCertificate.DNew.prime_12812068735795543296335863109729443078395976420948301486480361944446639314540322851821 : Nat.Prime 12812068735795543296335863109729443078395976420948301486480361944446639314540322851821 := TailCertificate.DNew.P1376F1.primeLeaf

#print axioms TailCertificate.DNew.prime_12812068735795543296335863109729443078395976420948301486480361944446639314540322851821

