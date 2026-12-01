module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T1030
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime14323 : Nat.Prime 14323 := by norm_num

private theorem ecPrime168559 : Nat.Prime 168559 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime301177 : Nat.Prime 301177 := by norm_num

private theorem ecPrime2847327359 : Nat.Prime 2847327359 := by
  refine fastPratt 2847327359 7 32 [2, 29, 163, 301177] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime163 | exact ecPrime301177

private theorem ecPrime2399 : Nat.Prime 2399 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime13487 : Nat.Prime 13487 := by norm_num

private theorem ecPrime54082871 : Nat.Prime 54082871 := by
  refine fastPratt 54082871 13 26 [2, 5, 401, 13487] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime401 | exact ecPrime13487

private theorem ecPrime619248872951 : Nat.Prime 619248872951 := by
  refine fastPratt 619248872951 11 40 [2, 5, 5, 229, 54082871] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime229 | exact ecPrime54082871

private theorem ecPrime5942312184837797 : Nat.Prime 5942312184837797 := by
  refine fastPratt 5942312184837797 2 53 [2, 2, 2399, 619248872951] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2399 | exact ecPrime619248872951

private theorem ecPrime7746244968464154686729796607418116266619423319349139729836468856387 : Nat.Prime 7746244968464154686729796607418116266619423319349139729836468856387 := by
  refine partialOrder 7746244968464154686729796607418116266619423319349139729836468856387 7475229546039278224282667287677051307540027985970659330909940673208 245092518008079179575624564838367066 118 [2, 3, 14323, 168559, 2847327359, 5942312184837797] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime14323 | exact ecPrime168559 | exact ecPrime2847327359 | exact ecPrime5942312184837797

public theorem hybridPrime7746244968464154686729796607418116266619423319349139729836468856387 : Nat.Prime 7746244968464154686729796607418116266619423319349139729836468856387 := ecPrime7746244968464154686729796607418116266619423319349139729836468856387

end TailCertificate.ECAll.T1030
