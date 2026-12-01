module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0817F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime37547 : Nat.Prime 37547 := by norm_num

public theorem primeLeaf : Nat.Prime 37547 := ecPrime37547

end TailCertificate.DNew.P0817F0

public theorem TailCertificate.DNew.prime_37547 : Nat.Prime 37547 := TailCertificate.DNew.P0817F0.primeLeaf

#print axioms TailCertificate.DNew.prime_37547


namespace TailCertificate.DNew.P0817F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime74203 : Nat.Prime 74203 := by norm_num

public theorem primeLeaf : Nat.Prime 74203 := ecPrime74203

end TailCertificate.DNew.P0817F1

public theorem TailCertificate.DNew.prime_74203 : Nat.Prime 74203 := TailCertificate.DNew.P0817F1.primeLeaf

#print axioms TailCertificate.DNew.prime_74203


namespace TailCertificate.DNew.P0817F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime2099809 : Nat.Prime 2099809 := by
  refine fastPratt 2099809 11 22 [2, 2, 2, 2, 2, 3, 3, 23, 317] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime317

private theorem ecPrime2439978059 : Nat.Prime 2439978059 := by
  refine fastPratt 2439978059 7 32 [2, 7, 83, 2099809] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime83 | exact ecPrime2099809

public theorem primeLeaf : Nat.Prime 2439978059 := ecPrime2439978059

end TailCertificate.DNew.P0817F2

public theorem TailCertificate.DNew.prime_2439978059 : Nat.Prime 2439978059 := TailCertificate.DNew.P0817F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2439978059


namespace TailCertificate.DNew.P0817F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime3187 : Nat.Prime 3187 := by norm_num

private theorem ecPrime201581 : Nat.Prime 201581 := by norm_num

private theorem ecPrime1360685054347 : Nat.Prime 1360685054347 := by
  refine fastPratt 1360685054347 2 41 [2, 3, 353, 3187, 201581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime353 | exact ecPrime3187 | exact ecPrime201581

private theorem ecPrime335501392480231097 : Nat.Prime 335501392480231097 := by
  refine fastPratt 335501392480231097 3 59 [2, 2, 2, 7, 7, 17, 37, 1360685054347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime37 | exact ecPrime1360685054347

public theorem primeLeaf : Nat.Prime 335501392480231097 := ecPrime335501392480231097

end TailCertificate.DNew.P0817F3

public theorem TailCertificate.DNew.prime_335501392480231097 : Nat.Prime 335501392480231097 := TailCertificate.DNew.P0817F3.primeLeaf

#print axioms TailCertificate.DNew.prime_335501392480231097


namespace TailCertificate.DNew.P0817F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime56377 : Nat.Prime 56377 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime36469 : Nat.Prime 36469 := by norm_num

private theorem ecPrime1750513 : Nat.Prime 1750513 := by
  refine fastPratt 1750513 5 21 [2, 2, 2, 2, 3, 36469] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime36469

private theorem ecPrime70020521 : Nat.Prime 70020521 := by
  refine fastPratt 70020521 3 27 [2, 2, 2, 5, 1750513] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1750513

private theorem ecPrime207061 : Nat.Prime 207061 := by norm_num

private theorem ecPrime24847321 : Nat.Prime 24847321 := by
  refine fastPratt 24847321 19 25 [2, 2, 2, 3, 5, 207061] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime207061

private theorem ecPrime298167853 : Nat.Prime 298167853 := by
  refine fastPratt 298167853 2 29 [2, 2, 3, 24847321] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime24847321

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime132739 : Nat.Prime 132739 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime662789 : Nat.Prime 662789 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime8501 : Nat.Prime 8501 := by norm_num

private theorem ecPrime6171727 : Nat.Prime 6171727 := by
  refine fastPratt 6171727 3 23 [2, 3, 11, 11, 8501] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime8501

private theorem ecPrime8181105533207 : Nat.Prime 8181105533207 := by
  refine fastPratt 8181105533207 5 43 [2, 662789, 6171727] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime662789 | exact ecPrime6171727

private theorem ecPrime443271004193468297943856529277377693113 : Nat.Prime 443271004193468297943856529277377693113 := by
  refine blsCheck 443271004193468297943856529277377693113 293797464715837446519775688076081919955 35931415501845144 1783790571867445 343337 1783790571867444 55 [2, 2, 2, 3, 3, 61, 8181105533207] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime8181105533207

private theorem ecPrime305376225595054931799994077848301657175796571331 : Nat.Prime 305376225595054931799994077848301657175796571331 := by
  refine fastPratt 305376225595054931799994077848301657175796571331 2 158 [2, 3, 5, 173, 132739, 443271004193468297943856529277377693113] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime173 | exact ecPrime132739 | exact ecPrime443271004193468297943856529277377693113

private theorem ecPrime22285122742859635267525828799705321104944769407191306599950088438647923 : Nat.Prime 22285122742859635267525828799705321104944769407191306599950088438647923 := by
  refine fastPratt 22285122742859635267525828799705321104944769407191306599950088438647923 2 234 [2, 31, 56377, 70020521, 298167853, 305376225595054931799994077848301657175796571331] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime56377 | exact ecPrime70020521 | exact ecPrime298167853 | exact ecPrime305376225595054931799994077848301657175796571331

public theorem primeLeaf : Nat.Prime 22285122742859635267525828799705321104944769407191306599950088438647923 := ecPrime22285122742859635267525828799705321104944769407191306599950088438647923

end TailCertificate.DNew.P0817F4

public theorem TailCertificate.DNew.prime_22285122742859635267525828799705321104944769407191306599950088438647923 : Nat.Prime 22285122742859635267525828799705321104944769407191306599950088438647923 := TailCertificate.DNew.P0817F4.primeLeaf

#print axioms TailCertificate.DNew.prime_22285122742859635267525828799705321104944769407191306599950088438647923

