module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1371F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime25013 : Nat.Prime 25013 := by norm_num

private theorem ecPrime38219 : Nat.Prime 38219 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime24967 : Nat.Prime 24967 := by norm_num

private theorem ecPrime39436574917 : Nat.Prime 39436574917 := by
  refine fastPratt 39436574917 2 36 [2, 2, 3, 23, 59, 97, 24967] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime59 | exact ecPrime97 | exact ecPrime24967

private theorem ecPrime150801021451033446797 : Nat.Prime 150801021451033446797 := by
  refine fastPratt 150801021451033446797 2 68 [2, 2, 25013, 38219, 39436574917] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime25013 | exact ecPrime38219 | exact ecPrime39436574917

public theorem primeLeaf : Nat.Prime 150801021451033446797 := ecPrime150801021451033446797

end TailCertificate.DNew.P1371F0

public theorem TailCertificate.DNew.prime_150801021451033446797 : Nat.Prime 150801021451033446797 := TailCertificate.DNew.P1371F0.primeLeaf

#print axioms TailCertificate.DNew.prime_150801021451033446797


namespace TailCertificate.DNew.P1371F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime756101 : Nat.Prime 756101 := by norm_num

private theorem ecPrime489953449 : Nat.Prime 489953449 := by
  refine fastPratt 489953449 7 29 [2, 2, 2, 3, 3, 3, 3, 756101] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime756101

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime859 : Nat.Prime 859 := by norm_num

private theorem ecPrime5976923 : Nat.Prime 5976923 := by
  refine fastPratt 5976923 2 23 [2, 7, 7, 71, 859] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime71 | exact ecPrime859

private theorem ecPrime11953847 : Nat.Prime 11953847 := by
  refine fastPratt 11953847 5 24 [2, 5976923] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5976923

private theorem ecPrime9993416093 : Nat.Prime 9993416093 := by
  refine fastPratt 9993416093 2 34 [2, 2, 11, 19, 11953847] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime19 | exact ecPrime11953847

private theorem ecPrime7760207385529477 : Nat.Prime 7760207385529477 := by
  refine fastPratt 7760207385529477 2 53 [2, 2, 3, 163, 397, 9993416093] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime163 | exact ecPrime397 | exact ecPrime9993416093

private theorem ecPrime64068272174931362113 : Nat.Prime 64068272174931362113 := by
  refine fastPratt 64068272174931362113 5 66 [2, 2, 2, 2, 2, 2, 3, 43, 7760207385529477] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime7760207385529477

private theorem ecPrime26908674313471172087461 : Nat.Prime 26908674313471172087461 := by
  refine fastPratt 26908674313471172087461 14 75 [2, 2, 3, 5, 7, 64068272174931362113] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime64068272174931362113

private theorem ecPrime484356137642481097574299 : Nat.Prime 484356137642481097574299 := by
  refine fastPratt 484356137642481097574299 2 79 [2, 3, 3, 26908674313471172087461] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime26908674313471172087461

private theorem ecPrime2847743522187028112085999945687013 : Nat.Prime 2847743522187028112085999945687013 := by
  refine fastPratt 2847743522187028112085999945687013 2 112 [2, 2, 3, 489953449, 484356137642481097574299] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime489953449 | exact ecPrime484356137642481097574299

public theorem primeLeaf : Nat.Prime 2847743522187028112085999945687013 := ecPrime2847743522187028112085999945687013

end TailCertificate.DNew.P1371F1

public theorem TailCertificate.DNew.prime_2847743522187028112085999945687013 : Nat.Prime 2847743522187028112085999945687013 := TailCertificate.DNew.P1371F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2847743522187028112085999945687013


namespace TailCertificate.DNew.P1371F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime47497 : Nat.Prime 47497 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime683 : Nat.Prime 683 := by norm_num

private theorem ecPrime1331851 : Nat.Prime 1331851 := by
  refine fastPratt 1331851 2 21 [2, 3, 5, 5, 13, 683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime683

private theorem ecPrime5281 : Nat.Prime 5281 := by norm_num

private theorem ecPrime2851741 : Nat.Prime 2851741 := by
  refine fastPratt 2851741 6 22 [2, 2, 3, 3, 3, 5, 5281] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime5281

private theorem ecPrime8760548353 : Nat.Prime 8760548353 := by
  refine fastPratt 8760548353 5 34 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2851741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2851741

private theorem ecPrime1356651936705072019421486456080942265304841115653282680738667 : Nat.Prime 1356651936705072019421486456080942265304841115653282680738667 := by
  refine blsCheck 1356651936705072019421486456080942265304841115653282680738667 725692036141320450011785836997570868351293315449883242463991 113974361169048168867063642 16618449404095631051032129 104436932 16618449404095631051032128 87 [2, 3, 151, 227, 47497, 1331851, 8760548353] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime151 | exact ecPrime227 | exact ecPrime47497 | exact ecPrime1331851 | exact ecPrime8760548353

public theorem primeLeaf : Nat.Prime 1356651936705072019421486456080942265304841115653282680738667 := ecPrime1356651936705072019421486456080942265304841115653282680738667

end TailCertificate.DNew.P1371F2

public theorem TailCertificate.DNew.prime_1356651936705072019421486456080942265304841115653282680738667 : Nat.Prime 1356651936705072019421486456080942265304841115653282680738667 := TailCertificate.DNew.P1371F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1356651936705072019421486456080942265304841115653282680738667

