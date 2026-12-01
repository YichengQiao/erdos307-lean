module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0912
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime607 : Nat.Prime 607 := by norm_num

private theorem ecPrime19843 : Nat.Prime 19843 := by norm_num

private theorem ecPrime229547 : Nat.Prime 229547 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime409 : Nat.Prime 409 := by norm_num

private theorem ecPrime1678324139 : Nat.Prime 1678324139 := by
  refine fastPratt 1678324139 2 31 [2, 67, 113, 271, 409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime113 | exact ecPrime271 | exact ecPrime409

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime367 : Nat.Prime 367 := by norm_num

private theorem ecPrime4187471 : Nat.Prime 4187471 := by
  refine fastPratt 4187471 7 22 [2, 5, 7, 163, 367] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime163 | exact ecPrime367

private theorem ecPrime5812209749 : Nat.Prime 5812209749 := by
  refine fastPratt 5812209749 2 33 [2, 2, 347, 4187471] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime347 | exact ecPrime4187471

private theorem ecPrime552906625110035579727582874858591553480828515510764195103935037361830542172946093976633368549 : Nat.Prime 552906625110035579727582874858591553480828515510764195103935037361830542172946093976633368549 := by
  refine blsCheck 552906625110035579727582874858591553480828515510764195103935037361830542172946093976633368549 39222327090769081756956534896746483750829660914095315520309213403585265858574742977193850723 107880948361530715989403773146468 1677564209947817581391103319545 47507511552090668905321437562 1677564209947817581391103319544 107 [2, 2, 607, 19843, 229547, 1678324139, 5812209749] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime607 | exact ecPrime19843 | exact ecPrime229547 | exact ecPrime1678324139 | exact ecPrime5812209749

public theorem hybridPrime552906625110035579727582874858591553480828515510764195103935037361830542172946093976633368549 : Nat.Prime 552906625110035579727582874858591553480828515510764195103935037361830542172946093976633368549 := ecPrime552906625110035579727582874858591553480828515510764195103935037361830542172946093976633368549

end TailCertificate.ECAll.T0912
