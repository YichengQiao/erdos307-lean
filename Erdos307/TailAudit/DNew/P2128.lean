module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2128F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime7027 : Nat.Prime 7027 := by norm_num

public theorem primeLeaf : Nat.Prime 7027 := ecPrime7027

end TailCertificate.DNew.P2128F0

public theorem TailCertificate.DNew.prime_7027 : Nat.Prime 7027 := TailCertificate.DNew.P2128F0.primeLeaf

#print axioms TailCertificate.DNew.prime_7027


namespace TailCertificate.DNew.P2128F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime761833 : Nat.Prime 761833 := by norm_num

private theorem ecPrime53328311 : Nat.Prime 53328311 := by
  refine fastPratt 53328311 7 26 [2, 5, 7, 761833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime761833

private theorem ecPrime4656628116521 : Nat.Prime 4656628116521 := by
  refine fastPratt 4656628116521 3 43 [2, 2, 2, 5, 37, 59, 53328311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37 | exact ecPrime59 | exact ecPrime53328311

public theorem primeLeaf : Nat.Prime 4656628116521 := ecPrime4656628116521

end TailCertificate.DNew.P2128F1

public theorem TailCertificate.DNew.prime_4656628116521 : Nat.Prime 4656628116521 := TailCertificate.DNew.P2128F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4656628116521


namespace TailCertificate.DNew.P2128F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime1063 : Nat.Prime 1063 := by norm_num

private theorem ecPrime300347 : Nat.Prime 300347 := by norm_num

private theorem ecPrime255286104180157 : Nat.Prime 255286104180157 := by
  refine fastPratt 255286104180157 2 48 [2, 2, 3, 3, 7, 19, 167, 1063, 300347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime167 | exact ecPrime1063 | exact ecPrime300347

private theorem ecPrime114368174672710337 : Nat.Prime 114368174672710337 := by
  refine fastPratt 114368174672710337 3 57 [2, 2, 2, 2, 2, 2, 7, 255286104180157] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime255286104180157

public theorem primeLeaf : Nat.Prime 114368174672710337 := ecPrime114368174672710337

end TailCertificate.DNew.P2128F2

public theorem TailCertificate.DNew.prime_114368174672710337 : Nat.Prime 114368174672710337 := TailCertificate.DNew.P2128F2.primeLeaf

#print axioms TailCertificate.DNew.prime_114368174672710337


namespace TailCertificate.DNew.P2128F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime32117 : Nat.Prime 32117 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime53047 : Nat.Prime 53047 := by norm_num

private theorem ecPrime344653 : Nat.Prime 344653 := by norm_num

private theorem ecPrime12834530999083 : Nat.Prime 12834530999083 := by
  refine fastPratt 12834530999083 2 44 [2, 3, 3, 3, 13, 53047, 344653] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime53047 | exact ecPrime344653

private theorem ecPrime19687813162243121534783 : Nat.Prime 19687813162243121534783 := by
  refine fastPratt 19687813162243121534783 7 75 [2, 11, 13, 167, 32117, 12834530999083] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime167 | exact ecPrime32117 | exact ecPrime12834530999083

public theorem primeLeaf : Nat.Prime 19687813162243121534783 := ecPrime19687813162243121534783

end TailCertificate.DNew.P2128F3

public theorem TailCertificate.DNew.prime_19687813162243121534783 : Nat.Prime 19687813162243121534783 := TailCertificate.DNew.P2128F3.primeLeaf

#print axioms TailCertificate.DNew.prime_19687813162243121534783


namespace TailCertificate.DNew.P2128F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime263201 : Nat.Prime 263201 := by norm_num

private theorem ecPrime95947 : Nat.Prime 95947 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime158489 : Nat.Prime 158489 := by norm_num

private theorem ecPrime12362143 : Nat.Prime 12362143 := by
  refine fastPratt 12362143 3 24 [2, 3, 13, 158489] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime158489

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime46199 : Nat.Prime 46199 := by norm_num

private theorem ecPrime80755853 : Nat.Prime 80755853 := by
  refine fastPratt 80755853 2 27 [2, 2, 19, 23, 46199] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime23 | exact ecPrime46199

private theorem ecPrime1838402727170702156797449535119548052329 : Nat.Prime 1838402727170702156797449535119548052329 := by
  refine blsCheck 1838402727170702156797449535119548052329 422221479095821307983250162781974745740 1094153681548784984 679318777114989727 1535 679318777114989726 60 [2, 2, 2, 137, 12362143, 80755853] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime137 | exact ecPrime12362143 | exact ecPrime80755853

private theorem ecPrime352778452927694719676489781092230553953621127 : Nat.Prime 352778452927694719676489781092230553953621127 := by
  refine fastPratt 352778452927694719676489781092230553953621127 5 148 [2, 95947, 1838402727170702156797449535119548052329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime95947 | exact ecPrime1838402727170702156797449535119548052329

private theorem ecPrime1485626265424354846617148589972098784498352547960433 : Nat.Prime 1485626265424354846617148589972098784498352547960433 := by
  refine fastPratt 1485626265424354846617148589972098784498352547960433 3 170 [2, 2, 2, 2, 263201, 352778452927694719676489781092230553953621127] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime263201 | exact ecPrime352778452927694719676489781092230553953621127

public theorem primeLeaf : Nat.Prime 1485626265424354846617148589972098784498352547960433 := ecPrime1485626265424354846617148589972098784498352547960433

end TailCertificate.DNew.P2128F4

public theorem TailCertificate.DNew.prime_1485626265424354846617148589972098784498352547960433 : Nat.Prime 1485626265424354846617148589972098784498352547960433 := TailCertificate.DNew.P2128F4.primeLeaf

#print axioms TailCertificate.DNew.prime_1485626265424354846617148589972098784498352547960433

