module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0568F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime20249 : Nat.Prime 20249 := by norm_num

private theorem ecPrime639337 : Nat.Prime 639337 := by norm_num

private theorem ecPrime49479363237487 : Nat.Prime 49479363237487 := by
  refine fastPratt 49479363237487 3 46 [2, 3, 7, 7, 13, 20249, 639337] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime20249 | exact ecPrime639337

public theorem primeLeaf : Nat.Prime 49479363237487 := ecPrime49479363237487

end TailCertificate.DNew.P0568F0

public theorem TailCertificate.DNew.prime_49479363237487 : Nat.Prime 49479363237487 := TailCertificate.DNew.P0568F0.primeLeaf

#print axioms TailCertificate.DNew.prime_49479363237487


namespace TailCertificate.DNew.P0568F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime1279 : Nat.Prime 1279 := by norm_num

private theorem ecPrime1010411 : Nat.Prime 1010411 := by
  refine fastPratt 1010411 2 20 [2, 5, 79, 1279] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime79 | exact ecPrime1279

private theorem ecPrime60624661 : Nat.Prime 60624661 := by
  refine fastPratt 60624661 2 26 [2, 2, 3, 5, 1010411] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1010411

private theorem ecPrime7317485980859124818017 : Nat.Prime 7317485980859124818017 := by
  refine blsCheck 7317485980859124818017 1009522211323615789612 5819967456 194056765 216 194056764 33 [2, 2, 2, 2, 2, 3, 60624661] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime60624661

public theorem primeLeaf : Nat.Prime 7317485980859124818017 := ecPrime7317485980859124818017

end TailCertificate.DNew.P0568F1

public theorem TailCertificate.DNew.prime_7317485980859124818017 : Nat.Prime 7317485980859124818017 := TailCertificate.DNew.P0568F1.primeLeaf

#print axioms TailCertificate.DNew.prime_7317485980859124818017


namespace TailCertificate.DNew.P0568F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime309432301 : Nat.Prime 309432301 := by
  refine fastPratt 309432301 2 29 [2, 2, 3, 5, 5, 17, 17, 43, 83] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime43 | exact ecPrime83

private theorem ecPrime977 : Nat.Prime 977 := by norm_num

private theorem ecPrime154279 : Nat.Prime 154279 := by norm_num

private theorem ecPrime18087669961 : Nat.Prime 18087669961 := by
  refine fastPratt 18087669961 19 35 [2, 2, 2, 3, 5, 977, 154279] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime977 | exact ecPrime154279

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime1697 : Nat.Prime 1697 := by norm_num

private theorem ecPrime2576047 : Nat.Prime 2576047 := by
  refine fastPratt 2576047 10 22 [2, 3, 11, 23, 1697] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime23 | exact ecPrime1697

private theorem ecPrime463688461 : Nat.Prime 463688461 := by
  refine fastPratt 463688461 2 29 [2, 2, 3, 3, 5, 2576047] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime2576047

private theorem ecPrime14229671491169 : Nat.Prime 14229671491169 := by
  refine fastPratt 14229671491169 3 44 [2, 2, 2, 2, 2, 7, 137, 463688461] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime137 | exact ecPrime463688461

private theorem ecPrime1802245599509975504580933373260803378731055174240701512524685544060828921937117 : Nat.Prime 1802245599509975504580933373260803378731055174240701512524685544060828921937117 := by
  refine blsCheck 1802245599509975504580933373260803378731055174240701512524685544060828921937117 160881771203537860591751497200719268981687168741882744991728272014222602079952 318568724854932904975022184340436 239374229536718970985583538509343 17758558058683 239374229536718970985583538509342 108 [2, 2, 309432301, 18087669961, 14229671491169] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime309432301 | exact ecPrime18087669961 | exact ecPrime14229671491169

public theorem primeLeaf : Nat.Prime 1802245599509975504580933373260803378731055174240701512524685544060828921937117 := ecPrime1802245599509975504580933373260803378731055174240701512524685544060828921937117

end TailCertificate.DNew.P0568F2

public theorem TailCertificate.DNew.prime_1802245599509975504580933373260803378731055174240701512524685544060828921937117 : Nat.Prime 1802245599509975504580933373260803378731055174240701512524685544060828921937117 := TailCertificate.DNew.P0568F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1802245599509975504580933373260803378731055174240701512524685544060828921937117

