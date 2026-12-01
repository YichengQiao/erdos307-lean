module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0296F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime4651 : Nat.Prime 4651 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime40699 : Nat.Prime 40699 := by norm_num

private theorem ecPrime165349 : Nat.Prime 165349 := by norm_num

private theorem ecPrime25417509237424108237 : Nat.Prime 25417509237424108237 := by
  refine partialOrder 25417509237424108237 5550993913931064445 80754467412 37 [2, 2, 3, 40699, 165349] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime40699 | exact ecPrime165349

private theorem ecPrime472867341853038109641149 : Nat.Prime 472867341853038109641149 := by
  refine fastPratt 472867341853038109641149 2 79 [2, 2, 4651, 25417509237424108237] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4651 | exact ecPrime25417509237424108237

private theorem ecPrime293177751948883627977512381 : Nat.Prime 293177751948883627977512381 := by
  refine fastPratt 293177751948883627977512381 2 88 [2, 2, 5, 31, 472867341853038109641149] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime472867341853038109641149

public theorem primeLeaf : Nat.Prime 293177751948883627977512381 := ecPrime293177751948883627977512381

end TailCertificate.DNew.P0296F0

public theorem TailCertificate.DNew.prime_293177751948883627977512381 : Nat.Prime 293177751948883627977512381 := TailCertificate.DNew.P0296F0.primeLeaf

#print axioms TailCertificate.DNew.prime_293177751948883627977512381


namespace TailCertificate.DNew.P0296F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime152083 : Nat.Prime 152083 := by norm_num

private theorem ecPrime11549 : Nat.Prime 11549 := by norm_num

private theorem ecPrime483317 : Nat.Prime 483317 := by norm_num

private theorem ecPrime1294984103657 : Nat.Prime 1294984103657 := by
  refine fastPratt 1294984103657 3 41 [2, 2, 2, 29, 11549, 483317] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime11549 | exact ecPrime483317

private theorem ecPrime10190778028705332329865827333300683206942319 : Nat.Prime 10190778028705332329865827333300683206942319 := by
  refine partialOrder 10190778028705332329865827333300683206942319 2905241096171594117357775259553928711055208 94546630743955221737046 77 [2, 3, 29, 31, 89, 152083, 1294984103657] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime31 | exact ecPrime89 | exact ecPrime152083 | exact ecPrime1294984103657

public theorem primeLeaf : Nat.Prime 10190778028705332329865827333300683206942319 := ecPrime10190778028705332329865827333300683206942319

end TailCertificate.DNew.P0296F1

public theorem TailCertificate.DNew.prime_10190778028705332329865827333300683206942319 : Nat.Prime 10190778028705332329865827333300683206942319 := TailCertificate.DNew.P0296F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10190778028705332329865827333300683206942319


namespace TailCertificate.DNew.P0296F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime605147 : Nat.Prime 605147 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime184879 : Nat.Prime 184879 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime825017 : Nat.Prime 825017 := by norm_num

private theorem ecPrime14850307 : Nat.Prime 14850307 := by
  refine fastPratt 14850307 2 24 [2, 3, 3, 825017] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime825017

private theorem ecPrime2138271125254209202603120711 : Nat.Prime 2138271125254209202603120711 := by
  refine blsCheck 2138271125254209202603120711 39545147179067312007346316 5791619730 5081521997 63747431 5081521996 33 [2, 3, 5, 13, 14850307] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime14850307

private theorem ecPrime786689640458087156904444084318648311 : Nat.Prime 786689640458087156904444084318648311 := by
  refine fastPratt 786689640458087156904444084318648311 7 120 [2, 5, 199, 184879, 2138271125254209202603120711] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime199 | exact ecPrime184879 | exact ecPrime2138271125254209202603120711

private theorem ecPrime221845300148099172032492188920620514366830123 : Nat.Prime 221845300148099172032492188920620514366830123 := by
  refine fastPratt 221845300148099172032492188920620514366830123 2 148 [2, 233, 605147, 786689640458087156904444084318648311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime233 | exact ecPrime605147 | exact ecPrime786689640458087156904444084318648311

public theorem primeLeaf : Nat.Prime 221845300148099172032492188920620514366830123 := ecPrime221845300148099172032492188920620514366830123

end TailCertificate.DNew.P0296F2

public theorem TailCertificate.DNew.prime_221845300148099172032492188920620514366830123 : Nat.Prime 221845300148099172032492188920620514366830123 := TailCertificate.DNew.P0296F2.primeLeaf

#print axioms TailCertificate.DNew.prime_221845300148099172032492188920620514366830123

