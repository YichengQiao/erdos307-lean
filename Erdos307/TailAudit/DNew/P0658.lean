module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0658F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime299027 : Nat.Prime 299027 := by norm_num

private theorem ecPrime74158697 : Nat.Prime 74158697 := by
  refine fastPratt 74158697 3 27 [2, 2, 2, 31, 299027] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime299027

public theorem primeLeaf : Nat.Prime 74158697 := ecPrime74158697

end TailCertificate.DNew.P0658F0

public theorem TailCertificate.DNew.prime_74158697 : Nat.Prime 74158697 := TailCertificate.DNew.P0658F0.primeLeaf

#print axioms TailCertificate.DNew.prime_74158697


namespace TailCertificate.DNew.P0658F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime9697 : Nat.Prime 9697 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime367519 : Nat.Prime 367519 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime983 : Nat.Prime 983 := by norm_num

private theorem ecPrime9377821 : Nat.Prime 9377821 := by
  refine fastPratt 9377821 2 24 [2, 2, 3, 3, 5, 53, 983] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime53 | exact ecPrime983

private theorem ecPrime26089098023 : Nat.Prime 26089098023 := by
  refine fastPratt 26089098023 5 35 [2, 13, 107, 9377821] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime107 | exact ecPrime9377821

private theorem ecPrime2431049774466067881880597444201 : Nat.Prime 2431049774466067881880597444201 := by
  refine partialOrder 2431049774466067881880597444201 1316994751324795430439366762273 5752943529788962200 63 [2, 2, 2, 3, 5, 5, 367519, 26089098023] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime367519 | exact ecPrime26089098023

private theorem ecPrime40169907985747672267015845421574733289 : Nat.Prime 40169907985747672267015845421574733289 := by
  refine fastPratt 40169907985747672267015845421574733289 13 125 [2, 2, 2, 3, 71, 9697, 2431049774466067881880597444201] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime9697 | exact ecPrime2431049774466067881880597444201

public theorem primeLeaf : Nat.Prime 40169907985747672267015845421574733289 := ecPrime40169907985747672267015845421574733289

end TailCertificate.DNew.P0658F1

public theorem TailCertificate.DNew.prime_40169907985747672267015845421574733289 : Nat.Prime 40169907985747672267015845421574733289 := TailCertificate.DNew.P0658F1.primeLeaf

#print axioms TailCertificate.DNew.prime_40169907985747672267015845421574733289


namespace TailCertificate.DNew.P0658F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime2089 : Nat.Prime 2089 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime15511 : Nat.Prime 15511 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime306913 : Nat.Prime 306913 := by norm_num

private theorem ecPrime224046491 : Nat.Prime 224046491 := by
  refine fastPratt 224046491 2 28 [2, 5, 73, 306913] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime73 | exact ecPrime306913

private theorem ecPrime63616738841519707 : Nat.Prime 63616738841519707 := by
  refine fastPratt 63616738841519707 2 56 [2, 3, 3, 3, 3, 113, 15511, 224046491] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime113 | exact ecPrime15511 | exact ecPrime224046491

private theorem ecPrime1907950590928941242591496105465385366852370382295816217992091 : Nat.Prime 1907950590928941242591496105465385366852370382295816217992091 := by
  refine blsCheck 1907950590928941242591496105465385366852370382295816217992091 1383644775636746641725262968663839684309857331857318783130272 1328953674399346679230 638947292558030897493 1080307619747856673 638947292558030897492 71 [2, 5, 2089, 63616738841519707] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime2089 | exact ecPrime63616738841519707

public theorem primeLeaf : Nat.Prime 1907950590928941242591496105465385366852370382295816217992091 := ecPrime1907950590928941242591496105465385366852370382295816217992091

end TailCertificate.DNew.P0658F2

public theorem TailCertificate.DNew.prime_1907950590928941242591496105465385366852370382295816217992091 : Nat.Prime 1907950590928941242591496105465385366852370382295816217992091 := TailCertificate.DNew.P0658F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1907950590928941242591496105465385366852370382295816217992091

