module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0917F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime513769 : Nat.Prime 513769 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime811 : Nat.Prime 811 := by norm_num

private theorem ecPrime11839 : Nat.Prime 11839 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime4639 : Nat.Prime 4639 := by norm_num

private theorem ecPrime28028839 : Nat.Prime 28028839 := by
  refine fastPratt 28028839 11 25 [2, 3, 19, 53, 4639] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime53 | exact ecPrime4639

private theorem ecPrime5661825479 : Nat.Prime 5661825479 := by
  refine fastPratt 5661825479 7 33 [2, 101, 28028839] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime101 | exact ecPrime28028839

private theorem ecPrime134060703691763 : Nat.Prime 134060703691763 := by
  refine fastPratt 134060703691763 2 47 [2, 11839, 5661825479] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11839 | exact ecPrime5661825479

private theorem ecPrime582756516519946090481 : Nat.Prime 582756516519946090481 := by
  refine fastPratt 582756516519946090481 3 69 [2, 2, 2, 2, 5, 67, 811, 134060703691763] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime67 | exact ecPrime811 | exact ecPrime134060703691763

private theorem ecPrime2174847319652438809675093 : Nat.Prime 2174847319652438809675093 := by
  refine fastPratt 2174847319652438809675093 5 81 [2, 2, 3, 311, 582756516519946090481] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime311 | exact ecPrime582756516519946090481

private theorem ecPrime5475108749595517790559017992033301 : Nat.Prime 5475108749595517790559017992033301 := by
  refine fastPratt 5475108749595517790559017992033301 2 113 [2, 2, 5, 5, 7, 7, 513769, 2174847319652438809675093] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime513769 | exact ecPrime2174847319652438809675093

public theorem primeLeaf : Nat.Prime 5475108749595517790559017992033301 := ecPrime5475108749595517790559017992033301

end TailCertificate.DNew.P0917F0

public theorem TailCertificate.DNew.prime_5475108749595517790559017992033301 : Nat.Prime 5475108749595517790559017992033301 := TailCertificate.DNew.P0917F0.primeLeaf

#print axioms TailCertificate.DNew.prime_5475108749595517790559017992033301


namespace TailCertificate.DNew.P0917F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime283 : Nat.Prime 283 := by norm_num

private theorem ecPrime1613 : Nat.Prime 1613 := by norm_num

private theorem ecPrime13901 : Nat.Prime 13901 := by norm_num

private theorem ecPrime573473 : Nat.Prime 573473 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime1459 : Nat.Prime 1459 := by norm_num

private theorem ecPrime207619 : Nat.Prime 207619 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime719 : Nat.Prime 719 := by norm_num

private theorem ecPrime60013 : Nat.Prime 60013 := by norm_num

private theorem ecPrime13429802760281 : Nat.Prime 13429802760281 := by
  refine fastPratt 13429802760281 3 44 [2, 2, 2, 5, 31, 251, 719, 60013] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime251 | exact ecPrime719 | exact ecPrime60013

private theorem ecPrime1710360375389833868488413493288021745202858345946900968859 : Nat.Prime 1710360375389833868488413493288021745202858345946900968859 := by
  refine blsCheck 1710360375389833868488413493288021745202858345946900968859 1145719397914031543781764764830449647793058903263118092526 315090908467439324709137454 77842657541244670995074369 17227 77842657541244670995074368 89 [2, 3, 3, 13, 331, 1459, 207619, 13429802760281] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime331 | exact ecPrime1459 | exact ecPrime207619 | exact ecPrime13429802760281

private theorem ecPrime9410641720396550167631734841818994663492434757677801168184128523807736034537 : Nat.Prime 9410641720396550167631734841818994663492434757677801168184128523807736034537 := by
  refine fastPratt 9410641720396550167631734841818994663492434757677801168184128523807736034537 5 253 [2, 2, 2, 3, 3, 3, 7, 283, 1613, 13901, 573473, 1710360375389833868488413493288021745202858345946900968859] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime283 | exact ecPrime1613 | exact ecPrime13901 | exact ecPrime573473 | exact ecPrime1710360375389833868488413493288021745202858345946900968859

public theorem primeLeaf : Nat.Prime 9410641720396550167631734841818994663492434757677801168184128523807736034537 := ecPrime9410641720396550167631734841818994663492434757677801168184128523807736034537

end TailCertificate.DNew.P0917F1

public theorem TailCertificate.DNew.prime_9410641720396550167631734841818994663492434757677801168184128523807736034537 : Nat.Prime 9410641720396550167631734841818994663492434757677801168184128523807736034537 := TailCertificate.DNew.P0917F1.primeLeaf

#print axioms TailCertificate.DNew.prime_9410641720396550167631734841818994663492434757677801168184128523807736034537

