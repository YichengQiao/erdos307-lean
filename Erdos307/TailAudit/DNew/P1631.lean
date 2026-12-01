module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1631F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime123887 : Nat.Prime 123887 := by norm_num

public theorem primeLeaf : Nat.Prime 123887 := ecPrime123887

end TailCertificate.DNew.P1631F0

public theorem TailCertificate.DNew.prime_123887 : Nat.Prime 123887 := TailCertificate.DNew.P1631F0.primeLeaf

#print axioms TailCertificate.DNew.prime_123887


namespace TailCertificate.DNew.P1631F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime134545051 : Nat.Prime 134545051 := by
  refine fastPratt 134545051 2 28 [2, 3, 3, 3, 3, 5, 5, 139, 239] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime139 | exact ecPrime239

private theorem ecPrime1345450511 : Nat.Prime 1345450511 := by
  refine fastPratt 1345450511 11 31 [2, 5, 134545051] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime134545051

private theorem ecPrime16145406133 : Nat.Prime 16145406133 := by
  refine fastPratt 16145406133 2 34 [2, 2, 3, 1345450511] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1345450511

private theorem ecPrime2097934072922021 : Nat.Prime 2097934072922021 := by
  refine fastPratt 2097934072922021 2 51 [2, 2, 5, 73, 89, 16145406133] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime73 | exact ecPrime89 | exact ecPrime16145406133

public theorem primeLeaf : Nat.Prime 2097934072922021 := ecPrime2097934072922021

end TailCertificate.DNew.P1631F1

public theorem TailCertificate.DNew.prime_2097934072922021 : Nat.Prime 2097934072922021 := TailCertificate.DNew.P1631F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2097934072922021


namespace TailCertificate.DNew.P1631F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime12647 : Nat.Prime 12647 := by norm_num

private theorem ecPrime643 : Nat.Prime 643 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime509 : Nat.Prime 509 := by norm_num

private theorem ecPrime21492017 : Nat.Prime 21492017 := by
  refine fastPratt 21492017 5 25 [2, 2, 2, 2, 7, 13, 29, 509] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime29 | exact ecPrime509

private theorem ecPrime165832403173 : Nat.Prime 165832403173 := by
  refine fastPratt 165832403173 2 38 [2, 2, 3, 643, 21492017] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime643 | exact ecPrime21492017

private theorem ecPrime16778259223431449 : Nat.Prime 16778259223431449 := by
  refine fastPratt 16778259223431449 3 54 [2, 2, 2, 12647, 165832403173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime12647 | exact ecPrime165832403173

private theorem ecPrime14093737747682417161 : Nat.Prime 14093737747682417161 := by
  refine fastPratt 14093737747682417161 11 64 [2, 2, 2, 3, 5, 7, 16778259223431449] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime16778259223431449

public theorem primeLeaf : Nat.Prime 14093737747682417161 := ecPrime14093737747682417161

end TailCertificate.DNew.P1631F2

public theorem TailCertificate.DNew.prime_14093737747682417161 : Nat.Prime 14093737747682417161 := TailCertificate.DNew.P1631F2.primeLeaf

#print axioms TailCertificate.DNew.prime_14093737747682417161


namespace TailCertificate.DNew.P1631F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime887 : Nat.Prime 887 := by norm_num

private theorem ecPrime18127 : Nat.Prime 18127 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime1847 : Nat.Prime 1847 := by norm_num

private theorem ecPrime69096271 : Nat.Prime 69096271 := by
  refine fastPratt 69096271 3 27 [2, 3, 5, 29, 43, 1847] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime29 | exact ecPrime43 | exact ecPrime1847

private theorem ecPrime709 : Nat.Prime 709 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime59564041 : Nat.Prime 59564041 := by
  refine fastPratt 59564041 23 26 [2, 2, 2, 3, 5, 47, 59, 179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime47 | exact ecPrime59 | exact ecPrime179

private theorem ecPrime168923620277 : Nat.Prime 168923620277 := by
  refine fastPratt 168923620277 2 38 [2, 2, 709, 59564041] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime709 | exact ecPrime59564041

private theorem ecPrime221004355025103066077106584482493756011657543556775813000183103067 : Nat.Prime 221004355025103066077106584482493756011657543556775813000183103067 := by
  refine blsCheck 221004355025103066077106584482493756011657543556775813000183103067 90350423273943875360433875199178503706896229890227584641826886446 1781737711957101938979863793602 1205627335789473277395160280301 69616 1205627335789473277395160280300 101 [2, 47, 101, 887, 18127, 69096271, 168923620277] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime101 | exact ecPrime887 | exact ecPrime18127 | exact ecPrime69096271 | exact ecPrime168923620277

private theorem ecPrime19890391952259275946939592603424438041049178920109823170016479276031 : Nat.Prime 19890391952259275946939592603424438041049178920109823170016479276031 := by
  refine fastPratt 19890391952259275946939592603424438041049178920109823170016479276031 3 224 [2, 3, 3, 5, 221004355025103066077106584482493756011657543556775813000183103067] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime221004355025103066077106584482493756011657543556775813000183103067

private theorem ecPrime2744874089411780080677663779272572449664786690975155597462274140092279 : Nat.Prime 2744874089411780080677663779272572449664786690975155597462274140092279 := by
  refine fastPratt 2744874089411780080677663779272572449664786690975155597462274140092279 3 231 [2, 3, 23, 19890391952259275946939592603424438041049178920109823170016479276031] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime19890391952259275946939592603424438041049178920109823170016479276031

public theorem primeLeaf : Nat.Prime 2744874089411780080677663779272572449664786690975155597462274140092279 := ecPrime2744874089411780080677663779272572449664786690975155597462274140092279

end TailCertificate.DNew.P1631F3

public theorem TailCertificate.DNew.prime_2744874089411780080677663779272572449664786690975155597462274140092279 : Nat.Prime 2744874089411780080677663779272572449664786690975155597462274140092279 := TailCertificate.DNew.P1631F3.primeLeaf

#print axioms TailCertificate.DNew.prime_2744874089411780080677663779272572449664786690975155597462274140092279

