module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1560F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime19577 : Nat.Prime 19577 := by norm_num

public theorem primeLeaf : Nat.Prime 19577 := ecPrime19577

end TailCertificate.DNew.P1560F0

public theorem TailCertificate.DNew.prime_19577 : Nat.Prime 19577 := TailCertificate.DNew.P1560F0.primeLeaf

#print axioms TailCertificate.DNew.prime_19577


namespace TailCertificate.DNew.P1560F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime1061 : Nat.Prime 1061 := by norm_num

private theorem ecPrime200797 : Nat.Prime 200797 := by norm_num

private theorem ecPrime264608184670062294346201369 : Nat.Prime 264608184670062294346201369 := by
  refine partialOrder 264608184670062294346201369 231784263405523578737014276 80025046840008 47 [2, 2, 2, 3, 3, 3, 37, 47, 1061, 200797] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime47 | exact ecPrime1061 | exact ecPrime200797

public theorem primeLeaf : Nat.Prime 264608184670062294346201369 := ecPrime264608184670062294346201369

end TailCertificate.DNew.P1560F1

public theorem TailCertificate.DNew.prime_264608184670062294346201369 : Nat.Prime 264608184670062294346201369 := TailCertificate.DNew.P1560F1.primeLeaf

#print axioms TailCertificate.DNew.prime_264608184670062294346201369


namespace TailCertificate.DNew.P1560F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime9473 : Nat.Prime 9473 := by norm_num

private theorem ecPrime3467119 : Nat.Prime 3467119 := by
  refine fastPratt 3467119 3 22 [2, 3, 61, 9473] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime9473

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime33036337 : Nat.Prime 33036337 := by
  refine fastPratt 33036337 7 25 [2, 2, 2, 2, 3, 3, 3, 3, 3, 29, 293] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime293

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime53569 : Nat.Prime 53569 := by norm_num

private theorem ecPrime13993294181 : Nat.Prime 13993294181 := by
  refine fastPratt 13993294181 2 34 [2, 2, 5, 37, 353, 53569] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37 | exact ecPrime353 | exact ecPrime53569

private theorem ecPrime127869981057395571100860817406192672701988636004664014166112565701589644779894279987 : Nat.Prime 127869981057395571100860817406192672701988636004664014166112565701589644779894279987 := by
  refine blsCheck 127869981057395571100860817406192672701988636004664014166112565701589644779894279987 11908872819151416440128820476489880256709676096105790466994883045003240418636030306 6318256021839019009621040706 1277821899686273805789886855 3203127019796764997350453721 1277821899686273805789886849 93 [2, 3, 3, 3, 73, 3467119, 33036337, 13993294181] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime73 | exact ecPrime3467119 | exact ecPrime33036337 | exact ecPrime13993294181

public theorem primeLeaf : Nat.Prime 127869981057395571100860817406192672701988636004664014166112565701589644779894279987 := ecPrime127869981057395571100860817406192672701988636004664014166112565701589644779894279987

end TailCertificate.DNew.P1560F2

public theorem TailCertificate.DNew.prime_127869981057395571100860817406192672701988636004664014166112565701589644779894279987 : Nat.Prime 127869981057395571100860817406192672701988636004664014166112565701589644779894279987 := TailCertificate.DNew.P1560F2.primeLeaf

#print axioms TailCertificate.DNew.prime_127869981057395571100860817406192672701988636004664014166112565701589644779894279987

