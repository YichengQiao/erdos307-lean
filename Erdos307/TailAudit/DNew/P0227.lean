module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0227F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime35053 : Nat.Prime 35053 := by norm_num

private theorem ecPrime3505301 : Nat.Prime 3505301 := by
  refine fastPratt 3505301 2 22 [2, 2, 5, 5, 35053] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime35053

private theorem ecPrime7010603 : Nat.Prime 7010603 := by
  refine fastPratt 7010603 2 23 [2, 3505301] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3505301

public theorem primeLeaf : Nat.Prime 7010603 := ecPrime7010603

end TailCertificate.DNew.P0227F0

public theorem TailCertificate.DNew.prime_7010603 : Nat.Prime 7010603 := TailCertificate.DNew.P0227F0.primeLeaf

#print axioms TailCertificate.DNew.prime_7010603


namespace TailCertificate.DNew.P0227F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime5113 : Nat.Prime 5113 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime580939 : Nat.Prime 580939 := by norm_num

private theorem ecPrime52284511 : Nat.Prime 52284511 := by
  refine fastPratt 52284511 3 26 [2, 3, 3, 5, 580939] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime580939

private theorem ecPrime5855865233 : Nat.Prime 5855865233 := by
  refine fastPratt 5855865233 3 33 [2, 2, 2, 2, 7, 52284511] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime52284511

private theorem ecPrime229453750709336018081 : Nat.Prime 229453750709336018081 := by
  refine fastPratt 229453750709336018081 3 68 [2, 2, 2, 2, 2, 5, 211, 227, 5113, 5855865233] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime211 | exact ecPrime227 | exact ecPrime5113 | exact ecPrime5855865233

public theorem primeLeaf : Nat.Prime 229453750709336018081 := ecPrime229453750709336018081

end TailCertificate.DNew.P0227F1

public theorem TailCertificate.DNew.prime_229453750709336018081 : Nat.Prime 229453750709336018081 := TailCertificate.DNew.P0227F1.primeLeaf

#print axioms TailCertificate.DNew.prime_229453750709336018081


namespace TailCertificate.DNew.P0227F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2281 : Nat.Prime 2281 := by norm_num

private theorem ecPrime4133 : Nat.Prime 4133 := by norm_num

private theorem ecPrime2051746948115129227811353 : Nat.Prime 2051746948115129227811353 := by
  refine blsCheck 2051746948115129227811353 1588332775345106914138885 1583798664 836797427 817944 836797426 31 [2, 2, 2, 3, 7, 2281, 4133] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime2281 | exact ecPrime4133

public theorem primeLeaf : Nat.Prime 2051746948115129227811353 := ecPrime2051746948115129227811353

end TailCertificate.DNew.P0227F2

public theorem TailCertificate.DNew.prime_2051746948115129227811353 : Nat.Prime 2051746948115129227811353 := TailCertificate.DNew.P0227F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2051746948115129227811353


namespace TailCertificate.DNew.P0227F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime1451 : Nat.Prime 1451 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime34261 : Nat.Prime 34261 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime3697 : Nat.Prime 3697 := by norm_num

private theorem ecPrime7719337 : Nat.Prime 7719337 := by
  refine fastPratt 7719337 5 23 [2, 2, 2, 3, 3, 29, 3697] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime3697

private theorem ecPrime29509357974209 : Nat.Prime 29509357974209 := by
  refine fastPratt 29509357974209 3 45 [2, 2, 2, 2, 2, 2, 7, 7, 23, 53, 7719337] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime23 | exact ecPrime53 | exact ecPrime7719337

private theorem ecPrime107115558990858874717453 : Nat.Prime 107115558990858874717453 := by
  refine fastPratt 107115558990858874717453 5 77 [2, 2, 3, 3, 3, 3, 3, 109, 34261, 29509357974209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime109 | exact ecPrime34261 | exact ecPrime29509357974209

private theorem ecPrime321346676972576624152359001 : Nat.Prime 321346676972576624152359001 := by
  refine fastPratt 321346676972576624152359001 7 89 [2, 2, 2, 3, 5, 5, 5, 107115558990858874717453] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime107115558990858874717453

private theorem ecPrime225907233201096290882828820457274303576474943149198301376948267 : Nat.Prime 225907233201096290882828820457274303576474943149198301376948267 := by
  refine partialOrder 225907233201096290882828820457274303576474943149198301376948267 149709331567740604229941213439608301098487271648494612253761790 14830311743702959328403188989804506 114 [2, 3, 3, 3, 19, 31, 1451, 321346676972576624152359001] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime31 | exact ecPrime1451 | exact ecPrime321346676972576624152359001

public theorem primeLeaf : Nat.Prime 225907233201096290882828820457274303576474943149198301376948267 := ecPrime225907233201096290882828820457274303576474943149198301376948267

end TailCertificate.DNew.P0227F3

public theorem TailCertificate.DNew.prime_225907233201096290882828820457274303576474943149198301376948267 : Nat.Prime 225907233201096290882828820457274303576474943149198301376948267 := TailCertificate.DNew.P0227F3.primeLeaf

#print axioms TailCertificate.DNew.prime_225907233201096290882828820457274303576474943149198301376948267

