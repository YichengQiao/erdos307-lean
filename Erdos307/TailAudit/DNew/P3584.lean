module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3584F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime3691 : Nat.Prime 3691 := by norm_num

private theorem ecPrime14476103 : Nat.Prime 14476103 := by
  refine fastPratt 14476103 5 24 [2, 37, 53, 3691] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime53 | exact ecPrime3691

private theorem ecPrime5067274566014595064307 : Nat.Prime 5067274566014595064307 := by
  refine blsCheck 5067274566014595064307 3048651666207362343713 9235753714 3749007803 59 3749007802 34 [2, 11, 29, 14476103] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime29 | exact ecPrime14476103

public theorem primeLeaf : Nat.Prime 5067274566014595064307 := ecPrime5067274566014595064307

end TailCertificate.DNew.P3584F0

public theorem TailCertificate.DNew.prime_5067274566014595064307 : Nat.Prime 5067274566014595064307 := TailCertificate.DNew.P3584F0.primeLeaf

#print axioms TailCertificate.DNew.prime_5067274566014595064307


namespace TailCertificate.DNew.P3584F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime2503 : Nat.Prime 2503 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime7559 : Nat.Prime 7559 := by norm_num

private theorem ecPrime2239 : Nat.Prime 2239 := by norm_num

private theorem ecPrime4481 : Nat.Prime 4481 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime163307 : Nat.Prime 163307 := by norm_num

private theorem ecPrime2348028047 : Nat.Prime 2348028047 := by
  refine fastPratt 2348028047 5 32 [2, 7, 13, 79, 163307] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime79 | exact ecPrime163307

private theorem ecPrime235576691264010731 : Nat.Prime 235576691264010731 := by
  refine fastPratt 235576691264010731 6 58 [2, 5, 2239, 4481, 2348028047] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime2239 | exact ecPrime4481 | exact ecPrime2348028047

private theorem ecPrime297291906736734505454261551 : Nat.Prime 297291906736734505454261551 := by
  refine fastPratt 297291906736734505454261551 3 88 [2, 3, 3, 5, 5, 7, 53, 7559, 235576691264010731] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime53 | exact ecPrime7559 | exact ecPrime235576691264010731

private theorem ecPrime718821506714936887268848095639799 : Nat.Prime 718821506714936887268848095639799 := by
  refine fastPratt 718821506714936887268848095639799 3 110 [2, 3, 7, 23, 2503, 297291906736734505454261551] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime23 | exact ecPrime2503 | exact ecPrime297291906736734505454261551

private theorem ecPrime2807199253743708727113287090940194238721 : Nat.Prime 2807199253743708727113287090940194238721 := by
  refine fastPratt 2807199253743708727113287090940194238721 19 132 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 113, 718821506714936887268848095639799] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime113 | exact ecPrime718821506714936887268848095639799

public theorem primeLeaf : Nat.Prime 2807199253743708727113287090940194238721 := ecPrime2807199253743708727113287090940194238721

end TailCertificate.DNew.P3584F1

public theorem TailCertificate.DNew.prime_2807199253743708727113287090940194238721 : Nat.Prime 2807199253743708727113287090940194238721 := TailCertificate.DNew.P3584F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2807199253743708727113287090940194238721


namespace TailCertificate.DNew.P3584F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime509449 : Nat.Prime 509449 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime1579 : Nat.Prime 1579 := by norm_num

private theorem ecPrime194327531 : Nat.Prime 194327531 := by
  refine fastPratt 194327531 2 28 [2, 5, 31, 397, 1579] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime397 | exact ecPrime1579

private theorem ecPrime112321312919 : Nat.Prime 112321312919 := by
  refine fastPratt 112321312919 7 37 [2, 17, 17, 194327531] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime194327531

private theorem ecPrime43821116288338034871954984620397395644480002019102571 : Nat.Prime 43821116288338034871954984620397395644480002019102571 := by
  refine blsCheck 43821116288338034871954984620397395644480002019102571 12435701652237778545394997754536184243686170546267009 24605451634466801330 23761554991351960539 72380362625113 23761554991351960538 65 [2, 5, 43, 509449, 112321312919] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime43 | exact ecPrime509449 | exact ecPrime112321312919

public theorem primeLeaf : Nat.Prime 43821116288338034871954984620397395644480002019102571 := ecPrime43821116288338034871954984620397395644480002019102571

end TailCertificate.DNew.P3584F2

public theorem TailCertificate.DNew.prime_43821116288338034871954984620397395644480002019102571 : Nat.Prime 43821116288338034871954984620397395644480002019102571 := TailCertificate.DNew.P3584F2.primeLeaf

#print axioms TailCertificate.DNew.prime_43821116288338034871954984620397395644480002019102571

