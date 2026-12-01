module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2627F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime114493 : Nat.Prime 114493 := by norm_num

private theorem ecPrime1144931 : Nat.Prime 1144931 := by
  refine fastPratt 1144931 2 21 [2, 5, 114493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime114493

private theorem ecPrime2289863 : Nat.Prime 2289863 := by
  refine fastPratt 2289863 5 22 [2, 1144931] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1144931

public theorem primeLeaf : Nat.Prime 2289863 := ecPrime2289863

end TailCertificate.DNew.P2627F0

public theorem TailCertificate.DNew.prime_2289863 : Nat.Prime 2289863 := TailCertificate.DNew.P2627F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2289863


namespace TailCertificate.DNew.P2627F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime281 : Nat.Prime 281 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime87244319 : Nat.Prime 87244319 := by
  refine fastPratt 87244319 7 27 [2, 7, 67, 281, 331] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime67 | exact ecPrime281 | exact ecPrime331

private theorem ecPrime30884488927 : Nat.Prime 30884488927 := by
  refine fastPratt 30884488927 3 35 [2, 3, 59, 87244319] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime87244319

public theorem primeLeaf : Nat.Prime 30884488927 := ecPrime30884488927

end TailCertificate.DNew.P2627F1

public theorem TailCertificate.DNew.prime_30884488927 : Nat.Prime 30884488927 := TailCertificate.DNew.P2627F1.primeLeaf

#print axioms TailCertificate.DNew.prime_30884488927


namespace TailCertificate.DNew.P2627F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5857 : Nat.Prime 5857 := by norm_num

private theorem ecPrime433 : Nat.Prime 433 := by norm_num

private theorem ecPrime23201 : Nat.Prime 23201 := by norm_num

private theorem ecPrime20092067 : Nat.Prime 20092067 := by
  refine fastPratt 20092067 2 25 [2, 433, 23201] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime433 | exact ecPrime23201

private theorem ecPrime941433891353 : Nat.Prime 941433891353 := by
  refine fastPratt 941433891353 3 40 [2, 2, 2, 5857, 20092067] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5857 | exact ecPrime20092067

public theorem primeLeaf : Nat.Prime 941433891353 := ecPrime941433891353

end TailCertificate.DNew.P2627F2

public theorem TailCertificate.DNew.prime_941433891353 : Nat.Prime 941433891353 := TailCertificate.DNew.P2627F2.primeLeaf

#print axioms TailCertificate.DNew.prime_941433891353


namespace TailCertificate.DNew.P2627F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime50587 : Nat.Prime 50587 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime773 : Nat.Prime 773 := by norm_num

private theorem ecPrime3325447 : Nat.Prime 3325447 := by
  refine fastPratt 3325447 5 22 [2, 3, 3, 239, 773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime239 | exact ecPrime773

private theorem ecPrime1177208239 : Nat.Prime 1177208239 := by
  refine fastPratt 1177208239 3 31 [2, 3, 59, 3325447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime3325447

private theorem ecPrime238205732745173 : Nat.Prime 238205732745173 := by
  refine fastPratt 238205732745173 2 48 [2, 2, 50587, 1177208239] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime50587 | exact ecPrime1177208239

private theorem ecPrime59438743467787401128003518505863763 : Nat.Prime 59438743467787401128003518505863763 := by
  refine partialOrder 59438743467787401128003518505863763 40104817887965486039183694811833147 5868912843375572374 63 [2, 97, 127, 238205732745173] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime97 | exact ecPrime127 | exact ecPrime238205732745173

public theorem primeLeaf : Nat.Prime 59438743467787401128003518505863763 := ecPrime59438743467787401128003518505863763

end TailCertificate.DNew.P2627F3

public theorem TailCertificate.DNew.prime_59438743467787401128003518505863763 : Nat.Prime 59438743467787401128003518505863763 := TailCertificate.DNew.P2627F3.primeLeaf

#print axioms TailCertificate.DNew.prime_59438743467787401128003518505863763


namespace TailCertificate.DNew.P2627F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime509 : Nat.Prime 509 := by norm_num

private theorem ecPrime2926751 : Nat.Prime 2926751 := by
  refine fastPratt 2926751 14 22 [2, 5, 5, 5, 23, 509] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime509

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime6091 : Nat.Prime 6091 := by norm_num

private theorem ecPrime20143 : Nat.Prime 20143 := by norm_num

private theorem ecPrime736146079 : Nat.Prime 736146079 := by
  refine fastPratt 736146079 6 30 [2, 3, 6091, 20143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime6091 | exact ecPrime20143

private theorem ecPrime18013312395580473433430221629264794895745522163 : Nat.Prime 18013312395580473433430221629264794895745522163 := by
  refine blsCheck 18013312395580473433430221629264794895745522163 8374209630293586496129200390571564327747329018 1469380098090062378 189803910303419891 8343058221 189803910303419890 61 [2, 11, 31, 2926751, 736146079] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime31 | exact ecPrime2926751 | exact ecPrime736146079

public theorem primeLeaf : Nat.Prime 18013312395580473433430221629264794895745522163 := ecPrime18013312395580473433430221629264794895745522163

end TailCertificate.DNew.P2627F4

public theorem TailCertificate.DNew.prime_18013312395580473433430221629264794895745522163 : Nat.Prime 18013312395580473433430221629264794895745522163 := TailCertificate.DNew.P2627F4.primeLeaf

#print axioms TailCertificate.DNew.prime_18013312395580473433430221629264794895745522163

