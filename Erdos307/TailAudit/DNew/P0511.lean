module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0511F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime22017367 : Nat.Prime 22017367 := by
  refine fastPratt 22017367 3 25 [2, 3, 3, 3, 7, 7, 53, 157] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime53 | exact ecPrime157

private theorem ecPrime352277873 : Nat.Prime 352277873 := by
  refine fastPratt 352277873 3 29 [2, 2, 2, 2, 22017367] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime22017367

public theorem primeLeaf : Nat.Prime 352277873 := ecPrime352277873

end TailCertificate.DNew.P0511F0

public theorem TailCertificate.DNew.prime_352277873 : Nat.Prime 352277873 := TailCertificate.DNew.P0511F0.primeLeaf

#print axioms TailCertificate.DNew.prime_352277873


namespace TailCertificate.DNew.P0511F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime929 : Nat.Prime 929 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime747283 : Nat.Prime 747283 := by norm_num

private theorem ecPrime1421332267 : Nat.Prime 1421332267 := by
  refine fastPratt 1421332267 2 31 [2, 3, 317, 747283] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime317 | exact ecPrime747283

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime327809 : Nat.Prime 327809 := by norm_num

private theorem ecPrime9733968854291479520729381 : Nat.Prime 9733968854291479520729381 := by
  refine blsCheck 9733968854291479520729381 3707176583874182321149720 2235657380 2072465361 1947508 2072465360 32 [2, 2, 5, 11, 31, 327809] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime31 | exact ecPrime327809

private theorem ecPrime554697515638440679098404323320751 : Nat.Prime 554697515638440679098404323320751 := by
  refine fastPratt 554697515638440679098404323320751 3 109 [2, 3, 3, 5, 5, 5, 19, 31, 43, 9733968854291479520729381] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19 | exact ecPrime31 | exact ecPrime43 | exact ecPrime9733968854291479520729381

private theorem ecPrime14648648090122709818628595222175400477949365861 : Nat.Prime 14648648090122709818628595222175400477949365861 := by
  refine fastPratt 14648648090122709818628595222175400477949365861 2 154 [2, 2, 5, 929, 1421332267, 554697515638440679098404323320751] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime929 | exact ecPrime1421332267 | exact ecPrime554697515638440679098404323320751

public theorem primeLeaf : Nat.Prime 14648648090122709818628595222175400477949365861 := ecPrime14648648090122709818628595222175400477949365861

end TailCertificate.DNew.P0511F1

public theorem TailCertificate.DNew.prime_14648648090122709818628595222175400477949365861 : Nat.Prime 14648648090122709818628595222175400477949365861 := TailCertificate.DNew.P0511F1.primeLeaf

#print axioms TailCertificate.DNew.prime_14648648090122709818628595222175400477949365861


namespace TailCertificate.DNew.P0511F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime773 : Nat.Prime 773 := by norm_num

private theorem ecPrime900737 : Nat.Prime 900737 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime1550449 : Nat.Prime 1550449 := by
  refine fastPratt 1550449 7 21 [2, 2, 2, 2, 3, 3, 3, 37, 97] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime97

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime162451 : Nat.Prime 162451 := by norm_num

private theorem ecPrime1801906493 : Nat.Prime 1801906493 := by
  refine fastPratt 1801906493 2 31 [2, 2, 47, 59, 162451] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime59 | exact ecPrime162451

private theorem ecPrime125845423680607971444051366562160887961196634934645721222647 : Nat.Prime 125845423680607971444051366562160887961196634934645721222647 := by
  refine blsCheck 125845423680607971444051366562160887961196634934645721222647 12085970746109777676901919267221487042217803650095173223739 634139538607531947597131782 517852765666499116687943945 312944 517852765666499116687943944 90 [2, 163, 773, 900737, 1550449, 1801906493] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime163 | exact ecPrime773 | exact ecPrime900737 | exact ecPrime1550449 | exact ecPrime1801906493

public theorem primeLeaf : Nat.Prime 125845423680607971444051366562160887961196634934645721222647 := ecPrime125845423680607971444051366562160887961196634934645721222647

end TailCertificate.DNew.P0511F2

public theorem TailCertificate.DNew.prime_125845423680607971444051366562160887961196634934645721222647 : Nat.Prime 125845423680607971444051366562160887961196634934645721222647 := TailCertificate.DNew.P0511F2.primeLeaf

#print axioms TailCertificate.DNew.prime_125845423680607971444051366562160887961196634934645721222647

