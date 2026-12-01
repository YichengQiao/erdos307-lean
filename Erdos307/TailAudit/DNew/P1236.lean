module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1236F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime270587 : Nat.Prime 270587 := by norm_num

public theorem primeLeaf : Nat.Prime 270587 := ecPrime270587

end TailCertificate.DNew.P1236F0

public theorem TailCertificate.DNew.prime_270587 : Nat.Prime 270587 := TailCertificate.DNew.P1236F0.primeLeaf

#print axioms TailCertificate.DNew.prime_270587


namespace TailCertificate.DNew.P1236F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime21943 : Nat.Prime 21943 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime256873 : Nat.Prime 256873 := by norm_num

private theorem ecPrime1027493 : Nat.Prime 1027493 := by
  refine fastPratt 1027493 2 20 [2, 2, 256873] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime256873

private theorem ecPrime2558457571 : Nat.Prime 2558457571 := by
  refine fastPratt 2558457571 3 32 [2, 3, 5, 83, 1027493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime83 | exact ecPrime1027493

private theorem ecPrime336841406882719 : Nat.Prime 336841406882719 := by
  refine fastPratt 336841406882719 3 49 [2, 3, 21943, 2558457571] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime21943 | exact ecPrime2558457571

public theorem primeLeaf : Nat.Prime 336841406882719 := ecPrime336841406882719

end TailCertificate.DNew.P1236F1

public theorem TailCertificate.DNew.prime_336841406882719 : Nat.Prime 336841406882719 := TailCertificate.DNew.P1236F1.primeLeaf

#print axioms TailCertificate.DNew.prime_336841406882719


namespace TailCertificate.DNew.P1236F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime388813 : Nat.Prime 388813 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime1721 : Nat.Prime 1721 := by norm_num

private theorem ecPrime9239 : Nat.Prime 9239 := by norm_num

private theorem ecPrime160591 : Nat.Prime 160591 := by norm_num

private theorem ecPrime38373218475533813 : Nat.Prime 38373218475533813 := by
  refine fastPratt 38373218475533813 2 56 [2, 2, 13, 17, 17, 1721, 9239, 160591] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime17 | exact ecPrime1721 | exact ecPrime9239 | exact ecPrime160591

private theorem ecPrime29840012390255456867939 : Nat.Prime 29840012390255456867939 := by
  refine fastPratt 29840012390255456867939 2 75 [2, 388813, 38373218475533813] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime388813 | exact ecPrime38373218475533813

public theorem primeLeaf : Nat.Prime 29840012390255456867939 := ecPrime29840012390255456867939

end TailCertificate.DNew.P1236F2

public theorem TailCertificate.DNew.prime_29840012390255456867939 : Nat.Prime 29840012390255456867939 := TailCertificate.DNew.P1236F2.primeLeaf

#print axioms TailCertificate.DNew.prime_29840012390255456867939


namespace TailCertificate.DNew.P1236F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime113497 : Nat.Prime 113497 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1009 : Nat.Prime 1009 := by norm_num

private theorem ecPrime57781 : Nat.Prime 57781 := by norm_num

private theorem ecPrime134059 : Nat.Prime 134059 := by norm_num

private theorem ecPrime3753653 : Nat.Prime 3753653 := by
  refine fastPratt 3753653 2 22 [2, 2, 7, 134059] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime134059

private theorem ecPrime120116897 : Nat.Prime 120116897 := by
  refine fastPratt 120116897 3 27 [2, 2, 2, 2, 2, 3753653] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3753653

private theorem ecPrime587 : Nat.Prime 587 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime431 : Nat.Prime 431 := by norm_num

private theorem ecPrime27067 : Nat.Prime 27067 := by norm_num

private theorem ecPrime303312803 : Nat.Prime 303312803 := by
  refine fastPratt 303312803 2 29 [2, 13, 431, 27067] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime431 | exact ecPrime27067

private theorem ecPrime4246379243 : Nat.Prime 4246379243 := by
  refine fastPratt 4246379243 2 32 [2, 7, 303312803] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime303312803

private theorem ecPrime24926246156411 : Nat.Prime 24926246156411 := by
  refine fastPratt 24926246156411 2 45 [2, 5, 587, 4246379243] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime587 | exact ecPrime4246379243

private theorem ecPrime420628408980464474352517322687549157484204848902788069 : Nat.Prime 420628408980464474352517322687549157484204848902788069 := by
  refine partialOrder 420628408980464474352517322687549157484204848902788069 334591475995501303536834011759446445403052855989045584 6227999063053524518320653372 93 [2, 2, 3, 3, 57781, 120116897, 24926246156411] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime57781 | exact ecPrime120116897 | exact ecPrime24926246156411

private theorem ecPrime89126953578870617470554895504264790979328165434011763940411 : Nat.Prime 89126953578870617470554895504264790979328165434011763940411 := by
  refine fastPratt 89126953578870617470554895504264790979328165434011763940411 3 196 [2, 3, 5, 7, 1009, 420628408980464474352517322687549157484204848902788069] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime1009 | exact ecPrime420628408980464474352517322687549157484204848902788069

private theorem ecPrime9346853069715156507255345732943927867165467324051966650877020394709 : Nat.Prime 9346853069715156507255345732943927867165467324051966650877020394709 := by
  refine fastPratt 9346853069715156507255345732943927867165467324051966650877020394709 2 223 [2, 2, 3, 7, 11, 113497, 89126953578870617470554895504264790979328165434011763940411] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime113497 | exact ecPrime89126953578870617470554895504264790979328165434011763940411

public theorem primeLeaf : Nat.Prime 9346853069715156507255345732943927867165467324051966650877020394709 := ecPrime9346853069715156507255345732943927867165467324051966650877020394709

end TailCertificate.DNew.P1236F3

public theorem TailCertificate.DNew.prime_9346853069715156507255345732943927867165467324051966650877020394709 : Nat.Prime 9346853069715156507255345732943927867165467324051966650877020394709 := TailCertificate.DNew.P1236F3.primeLeaf

#print axioms TailCertificate.DNew.prime_9346853069715156507255345732943927867165467324051966650877020394709

