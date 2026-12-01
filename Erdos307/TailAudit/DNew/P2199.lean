module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2199F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime6599 : Nat.Prime 6599 := by norm_num

private theorem ecPrime41143 : Nat.Prime 41143 := by norm_num

private theorem ecPrime1629015943 : Nat.Prime 1629015943 := by
  refine fastPratt 1629015943 3 31 [2, 3, 6599, 41143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime6599 | exact ecPrime41143

private theorem ecPrime48870478291 : Nat.Prime 48870478291 := by
  refine fastPratt 48870478291 3 36 [2, 3, 5, 1629015943] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1629015943

public theorem primeLeaf : Nat.Prime 48870478291 := ecPrime48870478291

end TailCertificate.DNew.P2199F0

public theorem TailCertificate.DNew.prime_48870478291 : Nat.Prime 48870478291 := TailCertificate.DNew.P2199F0.primeLeaf

#print axioms TailCertificate.DNew.prime_48870478291


namespace TailCertificate.DNew.P2199F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime579907 : Nat.Prime 579907 := by norm_num

private theorem ecPrime13917769 : Nat.Prime 13917769 := by
  refine fastPratt 13917769 7 24 [2, 2, 2, 3, 579907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime579907

private theorem ecPrime10326984599 : Nat.Prime 10326984599 := by
  refine fastPratt 10326984599 7 34 [2, 7, 53, 13917769] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime53 | exact ecPrime13917769

private theorem ecPrime1755587381831 : Nat.Prime 1755587381831 := by
  refine fastPratt 1755587381831 31 41 [2, 5, 17, 10326984599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime10326984599

public theorem primeLeaf : Nat.Prime 1755587381831 := ecPrime1755587381831

end TailCertificate.DNew.P2199F1

public theorem TailCertificate.DNew.prime_1755587381831 : Nat.Prime 1755587381831 := TailCertificate.DNew.P2199F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1755587381831


namespace TailCertificate.DNew.P2199F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime641 : Nat.Prime 641 := by norm_num

private theorem ecPrime284831 : Nat.Prime 284831 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime449 : Nat.Prime 449 := by norm_num

private theorem ecPrime121885541 : Nat.Prime 121885541 := by
  refine fastPratt 121885541 2 27 [2, 2, 5, 7, 7, 277, 449] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime277 | exact ecPrime449

private theorem ecPrime667603689564420331 : Nat.Prime 667603689564420331 := by
  refine fastPratt 667603689564420331 2 60 [2, 3, 5, 641, 284831, 121885541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime641 | exact ecPrime284831 | exact ecPrime121885541

public theorem primeLeaf : Nat.Prime 667603689564420331 := ecPrime667603689564420331

end TailCertificate.DNew.P2199F2

public theorem TailCertificate.DNew.prime_667603689564420331 : Nat.Prime 667603689564420331 := TailCertificate.DNew.P2199F2.primeLeaf

#print axioms TailCertificate.DNew.prime_667603689564420331


namespace TailCertificate.DNew.P2199F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime2897 : Nat.Prime 2897 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime6679 : Nat.Prime 6679 := by norm_num

private theorem ecPrime278073487 : Nat.Prime 278073487 := by
  refine fastPratt 278073487 3 29 [2, 3, 3, 3, 3, 257, 6679] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime257 | exact ecPrime6679

private theorem ecPrime1668440923 : Nat.Prime 1668440923 := by
  refine fastPratt 1668440923 3 31 [2, 3, 278073487] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime278073487

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime47609 : Nat.Prime 47609 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime1404229 : Nat.Prime 1404229 := by
  refine fastPratt 1404229 2 21 [2, 2, 3, 7, 73, 229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime73 | exact ecPrime229

private theorem ecPrime133707876923 : Nat.Prime 133707876923 := by
  refine fastPratt 133707876923 2 37 [2, 47609, 1404229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47609 | exact ecPrime1404229

private theorem ecPrime78085400123033 : Nat.Prime 78085400123033 := by
  refine fastPratt 78085400123033 3 47 [2, 2, 2, 73, 133707876923] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime73 | exact ecPrime133707876923

private theorem ecPrime9501555426145628619585048280898403807693508372998473688930235326981035663 : Nat.Prime 9501555426145628619585048280898403807693508372998473688930235326981035663 := by
  refine blsCheck 9501555426145628619585048280898403807693508372998473688930235326981035663 3624450746235053862982916749820523540304558561302508659136869515690259113 754847401651440869108385446 588526735054771639865788305 16675404487538766802 588526735054771639865788304 90 [2, 2897, 1668440923, 78085400123033] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2897 | exact ecPrime1668440923 | exact ecPrime78085400123033

public theorem primeLeaf : Nat.Prime 9501555426145628619585048280898403807693508372998473688930235326981035663 := ecPrime9501555426145628619585048280898403807693508372998473688930235326981035663

end TailCertificate.DNew.P2199F3

public theorem TailCertificate.DNew.prime_9501555426145628619585048280898403807693508372998473688930235326981035663 : Nat.Prime 9501555426145628619585048280898403807693508372998473688930235326981035663 := TailCertificate.DNew.P2199F3.primeLeaf

#print axioms TailCertificate.DNew.prime_9501555426145628619585048280898403807693508372998473688930235326981035663

