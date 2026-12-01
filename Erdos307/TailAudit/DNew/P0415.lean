module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0415F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime240203 : Nat.Prime 240203 := by norm_num

private theorem ecPrime4804061 : Nat.Prime 4804061 := by
  refine fastPratt 4804061 2 23 [2, 2, 5, 240203] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime240203

public theorem primeLeaf : Nat.Prime 4804061 := ecPrime4804061

end TailCertificate.DNew.P0415F0

public theorem TailCertificate.DNew.prime_4804061 : Nat.Prime 4804061 := TailCertificate.DNew.P0415F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4804061


namespace TailCertificate.DNew.P0415F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime787361 : Nat.Prime 787361 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime11755801 : Nat.Prime 11755801 := by
  refine fastPratt 11755801 31 24 [2, 2, 2, 3, 3, 3, 5, 5, 7, 311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime311

private theorem ecPrime518339316945017 : Nat.Prime 518339316945017 := by
  refine fastPratt 518339316945017 3 49 [2, 2, 2, 7, 787361, 11755801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime787361 | exact ecPrime11755801

public theorem primeLeaf : Nat.Prime 518339316945017 := ecPrime518339316945017

end TailCertificate.DNew.P0415F1

public theorem TailCertificate.DNew.prime_518339316945017 : Nat.Prime 518339316945017 := TailCertificate.DNew.P0415F1.primeLeaf

#print axioms TailCertificate.DNew.prime_518339316945017


namespace TailCertificate.DNew.P0415F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime46549 : Nat.Prime 46549 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime307 : Nat.Prime 307 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime107589736184269 : Nat.Prime 107589736184269 := by
  refine fastPratt 107589736184269 6 47 [2, 2, 3, 13, 107, 233, 251, 307, 359] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime107 | exact ecPrime233 | exact ecPrime251 | exact ecPrime307 | exact ecPrime359

private theorem ecPrime257301007292463639899057 : Nat.Prime 257301007292463639899057 := by
  refine fastPratt 257301007292463639899057 3 78 [2, 2, 2, 2, 13, 13, 19, 46549, 107589736184269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime19 | exact ecPrime46549 | exact ecPrime107589736184269

public theorem primeLeaf : Nat.Prime 257301007292463639899057 := ecPrime257301007292463639899057

end TailCertificate.DNew.P0415F2

public theorem TailCertificate.DNew.prime_257301007292463639899057 : Nat.Prime 257301007292463639899057 := TailCertificate.DNew.P0415F2.primeLeaf

#print axioms TailCertificate.DNew.prime_257301007292463639899057


namespace TailCertificate.DNew.P0415F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime3769 : Nat.Prime 3769 := by norm_num

private theorem ecPrime6491 : Nat.Prime 6491 := by norm_num

private theorem ecPrime11938714553 : Nat.Prime 11938714553 := by
  refine fastPratt 11938714553 3 34 [2, 2, 2, 61, 3769, 6491] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime3769 | exact ecPrime6491

private theorem ecPrime14480605210775407502678308293569 : Nat.Prime 14480605210775407502678308293569 := by
  refine blsCheck 14480605210775407502678308293569 14122884094353750387880321359433 815270939395264 641019308368693 21 641019308368692 50 [2, 2, 2, 2, 2, 2, 11, 97, 11938714553] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime97 | exact ecPrime11938714553

public theorem primeLeaf : Nat.Prime 14480605210775407502678308293569 := ecPrime14480605210775407502678308293569

end TailCertificate.DNew.P0415F3

public theorem TailCertificate.DNew.prime_14480605210775407502678308293569 : Nat.Prime 14480605210775407502678308293569 := TailCertificate.DNew.P0415F3.primeLeaf

#print axioms TailCertificate.DNew.prime_14480605210775407502678308293569


namespace TailCertificate.DNew.P0415F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime12569 : Nat.Prime 12569 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime887 : Nat.Prime 887 := by norm_num

private theorem ecPrime280221041 : Nat.Prime 280221041 := by
  refine fastPratt 280221041 6 29 [2, 2, 2, 2, 5, 11, 359, 887] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime359 | exact ecPrime887

private theorem ecPrime1604298190362267502387116045013259 : Nat.Prime 1604298190362267502387116045013259 := by
  refine blsCheck 1604298190362267502387116045013259 236229529114606069362782488055961 331077236846926 45176072689547 14636 45176072689546 49 [2, 47, 12569, 280221041] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime12569 | exact ecPrime280221041

public theorem primeLeaf : Nat.Prime 1604298190362267502387116045013259 := ecPrime1604298190362267502387116045013259

end TailCertificate.DNew.P0415F4

public theorem TailCertificate.DNew.prime_1604298190362267502387116045013259 : Nat.Prime 1604298190362267502387116045013259 := TailCertificate.DNew.P0415F4.primeLeaf

#print axioms TailCertificate.DNew.prime_1604298190362267502387116045013259

