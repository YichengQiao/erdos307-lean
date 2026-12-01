module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3520F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime2011 : Nat.Prime 2011 := by norm_num

private theorem ecPrime23339 : Nat.Prime 23339 := by norm_num

private theorem ecPrime211863366707 : Nat.Prime 211863366707 := by
  refine fastPratt 211863366707 2 38 [2, 37, 61, 2011, 23339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime61 | exact ecPrime2011 | exact ecPrime23339

public theorem primeLeaf : Nat.Prime 211863366707 := ecPrime211863366707

end TailCertificate.DNew.P3520F0

public theorem TailCertificate.DNew.prime_211863366707 : Nat.Prime 211863366707 := TailCertificate.DNew.P3520F0.primeLeaf

#print axioms TailCertificate.DNew.prime_211863366707


namespace TailCertificate.DNew.P3520F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime3527 : Nat.Prime 3527 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime4561651 : Nat.Prime 4561651 := by
  refine fastPratt 4561651 10 23 [2, 3, 3, 3, 5, 5, 31, 109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime31 | exact ecPrime109

private theorem ecPrime289600975387 : Nat.Prime 289600975387 := by
  refine fastPratt 289600975387 11 39 [2, 3, 3, 3527, 4561651] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3527 | exact ecPrime4561651

private theorem ecPrime1158403901549 : Nat.Prime 1158403901549 := by
  refine fastPratt 1158403901549 2 41 [2, 2, 289600975387] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime289600975387

public theorem primeLeaf : Nat.Prime 1158403901549 := ecPrime1158403901549

end TailCertificate.DNew.P3520F1

public theorem TailCertificate.DNew.prime_1158403901549 : Nat.Prime 1158403901549 := TailCertificate.DNew.P3520F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1158403901549


namespace TailCertificate.DNew.P3520F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime6779 : Nat.Prime 6779 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime2637001 : Nat.Prime 2637001 := by
  refine fastPratt 2637001 7 22 [2, 2, 2, 3, 3, 5, 5, 5, 293] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime293

private theorem ecPrime262137033479257 : Nat.Prime 262137033479257 := by
  refine fastPratt 262137033479257 10 48 [2, 2, 2, 3, 13, 47, 6779, 2637001] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime47 | exact ecPrime6779 | exact ecPrime2637001

private theorem ecPrime2621370334792571 : Nat.Prime 2621370334792571 := by
  refine fastPratt 2621370334792571 2 52 [2, 5, 262137033479257] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime262137033479257

private theorem ecPrime5242740669585143 : Nat.Prime 5242740669585143 := by
  refine fastPratt 5242740669585143 5 53 [2, 2621370334792571] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2621370334792571

public theorem primeLeaf : Nat.Prime 5242740669585143 := ecPrime5242740669585143

end TailCertificate.DNew.P3520F2

public theorem TailCertificate.DNew.prime_5242740669585143 : Nat.Prime 5242740669585143 := TailCertificate.DNew.P3520F2.primeLeaf

#print axioms TailCertificate.DNew.prime_5242740669585143


namespace TailCertificate.DNew.P3520F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime376687 : Nat.Prime 376687 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1993 : Nat.Prime 1993 := by norm_num

private theorem ecPrime2393 : Nat.Prime 2393 := by norm_num

private theorem ecPrime667694861 : Nat.Prime 667694861 := by
  refine fastPratt 667694861 2 30 [2, 2, 5, 7, 1993, 2393] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime1993 | exact ecPrime2393

private theorem ecPrime200706555336194587 : Nat.Prime 200706555336194587 := by
  refine fastPratt 200706555336194587 5 58 [2, 3, 7, 19, 376687, 667694861] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime376687 | exact ecPrime667694861

public theorem primeLeaf : Nat.Prime 200706555336194587 := ecPrime200706555336194587

end TailCertificate.DNew.P3520F3

public theorem TailCertificate.DNew.prime_200706555336194587 : Nat.Prime 200706555336194587 := TailCertificate.DNew.P3520F3.primeLeaf

#print axioms TailCertificate.DNew.prime_200706555336194587


namespace TailCertificate.DNew.P3520F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime5639 : Nat.Prime 5639 := by norm_num

private theorem ecPrime1996207 : Nat.Prime 1996207 := by
  refine fastPratt 1996207 5 21 [2, 3, 59, 5639] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime5639

private theorem ecPrime407226229 : Nat.Prime 407226229 := by
  refine fastPratt 407226229 6 29 [2, 2, 3, 17, 1996207] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime1996207

private theorem ecPrime2003 : Nat.Prime 2003 := by norm_num

private theorem ecPrime2551 : Nat.Prime 2551 := by norm_num

private theorem ecPrime273773 : Nat.Prime 273773 := by norm_num

private theorem ecPrime599836612947211093710877118881293803 : Nat.Prime 599836612947211093710877118881293803 := by
  refine blsCheck 599836612947211093710877118881293803 41321567157911229461469350777834828 2797770061538 777498732769 76631783570 777498732768 42 [2, 2003, 2551, 273773] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2003 | exact ecPrime2551 | exact ecPrime273773

private theorem ecPrime192484131102420775609970731058678211540966002957 : Nat.Prime 192484131102420775609970731058678211540966002957 := by
  refine fastPratt 192484131102420775609970731058678211540966002957 2 158 [2, 2, 197, 407226229, 599836612947211093710877118881293803] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime197 | exact ecPrime407226229 | exact ecPrime599836612947211093710877118881293803

private theorem ecPrime84168690911942147075625561394414573629787449909025133 : Nat.Prime 84168690911942147075625561394414573629787449909025133 := by
  refine fastPratt 84168690911942147075625561394414573629787449909025133 2 176 [2, 2, 7, 7, 23, 97, 192484131102420775609970731058678211540966002957] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime23 | exact ecPrime97 | exact ecPrime192484131102420775609970731058678211540966002957

public theorem primeLeaf : Nat.Prime 84168690911942147075625561394414573629787449909025133 := ecPrime84168690911942147075625561394414573629787449909025133

end TailCertificate.DNew.P3520F4

public theorem TailCertificate.DNew.prime_84168690911942147075625561394414573629787449909025133 : Nat.Prime 84168690911942147075625561394414573629787449909025133 := TailCertificate.DNew.P3520F4.primeLeaf

#print axioms TailCertificate.DNew.prime_84168690911942147075625561394414573629787449909025133

