module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1057F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime337 : Nat.Prime 337 := by norm_num

private theorem ecPrime907 : Nat.Prime 907 := by norm_num

private theorem ecPrime3821828091313 : Nat.Prime 3821828091313 := by
  refine fastPratt 3821828091313 10 42 [2, 2, 2, 2, 3, 7, 11, 17, 199, 337, 907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime17 | exact ecPrime199 | exact ecPrime337 | exact ecPrime907

public theorem primeLeaf : Nat.Prime 3821828091313 := ecPrime3821828091313

end TailCertificate.DNew.P1057F0

public theorem TailCertificate.DNew.prime_3821828091313 : Nat.Prime 3821828091313 := TailCertificate.DNew.P1057F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3821828091313


namespace TailCertificate.DNew.P1057F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1151 : Nat.Prime 1151 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime433 : Nat.Prime 433 := by norm_num

private theorem ecPrime6679 : Nat.Prime 6679 := by norm_num

private theorem ecPrime10058400347 : Nat.Prime 10058400347 := by
  refine fastPratt 10058400347 2 34 [2, 37, 47, 433, 6679] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime47 | exact ecPrime433 | exact ecPrime6679

private theorem ecPrime46308875197589 : Nat.Prime 46308875197589 := by
  refine fastPratt 46308875197589 2 46 [2, 2, 1151, 10058400347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1151 | exact ecPrime10058400347

private theorem ecPrime15004075564018837 : Nat.Prime 15004075564018837 := by
  refine fastPratt 15004075564018837 2 54 [2, 2, 3, 3, 3, 3, 46308875197589] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime46308875197589

public theorem primeLeaf : Nat.Prime 15004075564018837 := ecPrime15004075564018837

end TailCertificate.DNew.P1057F1

public theorem TailCertificate.DNew.prime_15004075564018837 : Nat.Prime 15004075564018837 := TailCertificate.DNew.P1057F1.primeLeaf

#print axioms TailCertificate.DNew.prime_15004075564018837


namespace TailCertificate.DNew.P1057F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime51137 : Nat.Prime 51137 := by norm_num

private theorem ecPrime97364849 : Nat.Prime 97364849 := by
  refine fastPratt 97364849 3 27 [2, 2, 2, 2, 7, 17, 51137] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime51137

private theorem ecPrime245578509777285129493614283062253 : Nat.Prime 245578509777285129493614283062253 := by
  refine blsCheck 245578509777285129493614283062253 161365173058820322103434728950212 71271069468 68659726105 48346362963 68659726103 37 [2, 2, 3, 61, 97364849] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime97364849

public theorem primeLeaf : Nat.Prime 245578509777285129493614283062253 := ecPrime245578509777285129493614283062253

end TailCertificate.DNew.P1057F2

public theorem TailCertificate.DNew.prime_245578509777285129493614283062253 : Nat.Prime 245578509777285129493614283062253 := TailCertificate.DNew.P1057F2.primeLeaf

#print axioms TailCertificate.DNew.prime_245578509777285129493614283062253


namespace TailCertificate.DNew.P1057F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime30851 : Nat.Prime 30851 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime142537 : Nat.Prime 142537 := by norm_num

private theorem ecPrime1425371 : Nat.Prime 1425371 := by
  refine fastPratt 1425371 6 21 [2, 5, 142537] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime142537

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime2153 : Nat.Prime 2153 := by norm_num

private theorem ecPrime80713 : Nat.Prime 80713 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime6803 : Nat.Prime 6803 := by norm_num

private theorem ecPrime3687227 : Nat.Prime 3687227 := by
  refine fastPratt 3687227 2 22 [2, 271, 6803] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime271 | exact ecPrime6803

private theorem ecPrime595214305703 : Nat.Prime 595214305703 := by
  refine fastPratt 595214305703 5 40 [2, 80713, 3687227] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime80713 | exact ecPrime3687227

private theorem ecPrime551043452076780371 : Nat.Prime 551043452076780371 := by
  refine fastPratt 551043452076780371 2 59 [2, 5, 43, 2153, 595214305703] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime43 | exact ecPrime2153 | exact ecPrime595214305703

private theorem ecPrime2772297497515573876631112113432739250393126754569 : Nat.Prime 2772297497515573876631112113432739250393126754569 := by
  refine partialOrder 2772297497515573876631112113432739250393126754569 2224234104302530118516105248953590510251707714028 1744678892458146110065716059352 101 [2, 2, 2, 3, 3, 30851, 1425371, 551043452076780371] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime30851 | exact ecPrime1425371 | exact ecPrime551043452076780371

public theorem primeLeaf : Nat.Prime 2772297497515573876631112113432739250393126754569 := ecPrime2772297497515573876631112113432739250393126754569

end TailCertificate.DNew.P1057F3

public theorem TailCertificate.DNew.prime_2772297497515573876631112113432739250393126754569 : Nat.Prime 2772297497515573876631112113432739250393126754569 := TailCertificate.DNew.P1057F3.primeLeaf

#print axioms TailCertificate.DNew.prime_2772297497515573876631112113432739250393126754569

