module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0714
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime503 : Nat.Prime 503 := by norm_num

private theorem ecPrime148627 : Nat.Prime 148627 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime4219 : Nat.Prime 4219 := by norm_num

private theorem ecPrime3746473 : Nat.Prime 3746473 := by
  refine fastPratt 3746473 7 22 [2, 2, 2, 3, 37, 4219] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime4219

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime95279 : Nat.Prime 95279 := by norm_num

private theorem ecPrime99471277 : Nat.Prime 99471277 := by
  refine fastPratt 99471277 2 27 [2, 2, 3, 3, 29, 95279] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime95279

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime4751 : Nat.Prime 4751 := by norm_num

private theorem ecPrime17939 : Nat.Prime 17939 := by norm_num

private theorem ecPrime340912757 : Nat.Prime 340912757 := by
  refine fastPratt 340912757 2 29 [2, 2, 4751, 17939] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4751 | exact ecPrime17939

private theorem ecPrime6818255141 : Nat.Prime 6818255141 := by
  refine fastPratt 6818255141 3 33 [2, 2, 5, 340912757] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime340912757

private theorem ecPrime746717600567891284223848793756398863411843605794156750824905733502544233073257 : Nat.Prime 746717600567891284223848793756398863411843605794156750824905733502544233073257 := by
  refine blsCheck 746717600567891284223848793756398863411843605794156750824905733502544233073257 658580265370855772465908601044965990366430730483963448021901762422241519352946 4559009399590093657566645399795384 3656066141599081377528298096300987 35926541608 3656066141599081377528298096300986 112 [2, 2, 2, 3, 503, 148627, 3746473, 99471277, 6818255141] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime503 | exact ecPrime148627 | exact ecPrime3746473 | exact ecPrime99471277 | exact ecPrime6818255141

public theorem hybridPrime746717600567891284223848793756398863411843605794156750824905733502544233073257 : Nat.Prime 746717600567891284223848793756398863411843605794156750824905733502544233073257 := ecPrime746717600567891284223848793756398863411843605794156750824905733502544233073257

end TailCertificate.ECAll.T0714
