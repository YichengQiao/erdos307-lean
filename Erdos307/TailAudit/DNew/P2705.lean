module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2705F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime1459 : Nat.Prime 1459 := by norm_num

private theorem ecPrime91369 : Nat.Prime 91369 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime1327 : Nat.Prime 1327 := by norm_num

private theorem ecPrime430303637 : Nat.Prime 430303637 := by
  refine fastPratt 430303637 2 29 [2, 2, 7, 37, 313, 1327] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime37 | exact ecPrime313 | exact ecPrime1327

private theorem ecPrime6539341710143749279 : Nat.Prime 6539341710143749279 := by
  refine fastPratt 6539341710143749279 3 63 [2, 3, 19, 1459, 91369, 430303637] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime1459 | exact ecPrime91369 | exact ecPrime430303637

public theorem primeLeaf : Nat.Prime 6539341710143749279 := ecPrime6539341710143749279

end TailCertificate.DNew.P2705F0

public theorem TailCertificate.DNew.prime_6539341710143749279 : Nat.Prime 6539341710143749279 := TailCertificate.DNew.P2705F0.primeLeaf

#print axioms TailCertificate.DNew.prime_6539341710143749279


namespace TailCertificate.DNew.P2705F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime24229 : Nat.Prime 24229 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime746303 : Nat.Prime 746303 := by norm_num

private theorem ecPrime176127509 : Nat.Prime 176127509 := by
  refine fastPratt 176127509 3 28 [2, 2, 59, 746303] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime746303

private theorem ecPrime352255019 : Nat.Prime 352255019 := by
  refine fastPratt 352255019 2 29 [2, 176127509] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime176127509

private theorem ecPrime39688948870248337023430234502802919417 : Nat.Prime 39688948870248337023430234502802919417 := by
  refine blsCheck 39688948870248337023430234502802919417 25853178147593816139624329309194828836 1433844191698968 492783959643349 19304816 492783959643348 51 [2, 2, 2, 3, 7, 24229, 352255019] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime24229 | exact ecPrime352255019

public theorem primeLeaf : Nat.Prime 39688948870248337023430234502802919417 := ecPrime39688948870248337023430234502802919417

end TailCertificate.DNew.P2705F1

public theorem TailCertificate.DNew.prime_39688948870248337023430234502802919417 : Nat.Prime 39688948870248337023430234502802919417 := TailCertificate.DNew.P2705F1.primeLeaf

#print axioms TailCertificate.DNew.prime_39688948870248337023430234502802919417


namespace TailCertificate.DNew.P2705F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11257 : Nat.Prime 11257 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime788093 : Nat.Prime 788093 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime9539 : Nat.Prime 9539 := by norm_num

private theorem ecPrime6372053 : Nat.Prime 6372053 := by
  refine fastPratt 6372053 2 23 [2, 2, 167, 9539] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime167 | exact ecPrime9539

private theorem ecPrime75567600451451593 : Nat.Prime 75567600451451593 := by
  refine fastPratt 75567600451451593 5 57 [2, 2, 2, 3, 3, 11, 19, 788093, 6372053] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime19 | exact ecPrime788093 | exact ecPrime6372053

private theorem ecPrime312537531744260002795690367065472826371761847549600443 : Nat.Prime 312537531744260002795690367065472826371761847549600443 := by
  refine blsCheck 312537531744260002795690367065472826371761847549600443 94391855838895552755604487330347058763186573691175368 15311960609075830483218 11815345578347452678267 1333031989 11815345578347452678266 74 [2, 3, 3, 11257, 75567600451451593] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11257 | exact ecPrime75567600451451593

public theorem primeLeaf : Nat.Prime 312537531744260002795690367065472826371761847549600443 := ecPrime312537531744260002795690367065472826371761847549600443

end TailCertificate.DNew.P2705F2

public theorem TailCertificate.DNew.prime_312537531744260002795690367065472826371761847549600443 : Nat.Prime 312537531744260002795690367065472826371761847549600443 := TailCertificate.DNew.P2705F2.primeLeaf

#print axioms TailCertificate.DNew.prime_312537531744260002795690367065472826371761847549600443

