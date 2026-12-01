module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3029F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime25969 : Nat.Prime 25969 := by norm_num

private theorem ecPrime896191 : Nat.Prime 896191 := by norm_num

private theorem ecPrime8936902686337 : Nat.Prime 8936902686337 := by
  refine fastPratt 8936902686337 5 44 [2, 2, 2, 2, 2, 2, 2, 3, 25969, 896191] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime25969 | exact ecPrime896191

private theorem ecPrime29849254972365581 : Nat.Prime 29849254972365581 := by
  refine fastPratt 29849254972365581 2 55 [2, 2, 5, 167, 8936902686337] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime167 | exact ecPrime8936902686337

public theorem primeLeaf : Nat.Prime 29849254972365581 := ecPrime29849254972365581

end TailCertificate.DNew.P3029F0

public theorem TailCertificate.DNew.prime_29849254972365581 : Nat.Prime 29849254972365581 := TailCertificate.DNew.P3029F0.primeLeaf

#print axioms TailCertificate.DNew.prime_29849254972365581


namespace TailCertificate.DNew.P3029F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime15077 : Nat.Prime 15077 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime2647 : Nat.Prime 2647 := by norm_num

private theorem ecPrime16146701 : Nat.Prime 16146701 := by
  refine fastPratt 16146701 2 24 [2, 2, 5, 5, 61, 2647] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime61 | exact ecPrime2647

private theorem ecPrime152279346503704355031456202652386098312427309 : Nat.Prime 152279346503704355031456202652386098312427309 := by
  refine blsCheck 152279346503704355031456202652386098312427309 64019718180012921887287978379327317805213772 3864913943070852 672050600753107 10194392435686 672050600753106 52 [2, 2, 3, 3, 3, 3, 7, 7, 15077, 16146701] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime15077 | exact ecPrime16146701

public theorem primeLeaf : Nat.Prime 152279346503704355031456202652386098312427309 := ecPrime152279346503704355031456202652386098312427309

end TailCertificate.DNew.P3029F1

public theorem TailCertificate.DNew.prime_152279346503704355031456202652386098312427309 : Nat.Prime 152279346503704355031456202652386098312427309 := TailCertificate.DNew.P3029F1.primeLeaf

#print axioms TailCertificate.DNew.prime_152279346503704355031456202652386098312427309


namespace TailCertificate.DNew.P3029F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime5783 : Nat.Prime 5783 := by norm_num

private theorem ecPrime21940703 : Nat.Prime 21940703 := by
  refine fastPratt 21940703 5 25 [2, 7, 271, 5783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime271 | exact ecPrime5783

private theorem ecPrime570458279 : Nat.Prime 570458279 := by
  refine fastPratt 570458279 17 30 [2, 13, 21940703] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime21940703

private theorem ecPrime1293799376773 : Nat.Prime 1293799376773 := by
  refine fastPratt 1293799376773 2 41 [2, 2, 3, 3, 3, 3, 7, 570458279] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime570458279

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime659 : Nat.Prime 659 := by norm_num

private theorem ecPrime3011 : Nat.Prime 3011 := by norm_num

private theorem ecPrime8353 : Nat.Prime 8353 := by norm_num

private theorem ecPrime485462923184414302597633 : Nat.Prime 485462923184414302597633 := by
  refine blsCheck 485462923184414302597633 131594123913122001603810 38631756288 11100457489 325 11100457488 36 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3011, 8353] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3011 | exact ecPrime8353

private theorem ecPrime303798654393582190763286698312377 : Nat.Prime 303798654393582190763286698312377 := by
  refine fastPratt 303798654393582190763286698312377 5 108 [2, 2, 2, 3, 3, 11, 11, 109, 659, 485462923184414302597633] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime109 | exact ecPrime659 | exact ecPrime485462923184414302597633

private theorem ecPrime4094055773231985911775688082674142815846637489137 : Nat.Prime 4094055773231985911775688082674142815846637489137 := by
  refine fastPratt 4094055773231985911775688082674142815846637489137 10 162 [2, 2, 2, 2, 3, 7, 31, 1293799376773, 303798654393582190763286698312377] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime31 | exact ecPrime1293799376773 | exact ecPrime303798654393582190763286698312377

public theorem primeLeaf : Nat.Prime 4094055773231985911775688082674142815846637489137 := ecPrime4094055773231985911775688082674142815846637489137

end TailCertificate.DNew.P3029F2

public theorem TailCertificate.DNew.prime_4094055773231985911775688082674142815846637489137 : Nat.Prime 4094055773231985911775688082674142815846637489137 := TailCertificate.DNew.P3029F2.primeLeaf

#print axioms TailCertificate.DNew.prime_4094055773231985911775688082674142815846637489137

