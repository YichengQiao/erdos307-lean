module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0189F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime1039 : Nat.Prime 1039 := by norm_num

private theorem ecPrime28027793861 : Nat.Prime 28027793861 := by
  refine fastPratt 28027793861 10 35 [2, 2, 5, 11, 11, 71, 157, 1039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime71 | exact ecPrime157 | exact ecPrime1039

private theorem ecPrime139746580190947 : Nat.Prime 139746580190947 := by
  refine fastPratt 139746580190947 2 47 [2, 3, 3, 277, 28027793861] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime277 | exact ecPrime28027793861

public theorem primeLeaf : Nat.Prime 139746580190947 := ecPrime139746580190947

end TailCertificate.DNew.P0189F0

public theorem TailCertificate.DNew.prime_139746580190947 : Nat.Prime 139746580190947 := TailCertificate.DNew.P0189F0.primeLeaf

#print axioms TailCertificate.DNew.prime_139746580190947


namespace TailCertificate.DNew.P0189F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime509 : Nat.Prime 509 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime2741 : Nat.Prime 2741 := by norm_num

private theorem ecPrime2401117 : Nat.Prime 2401117 := by
  refine fastPratt 2401117 2 22 [2, 2, 3, 73, 2741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime73 | exact ecPrime2741

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime10348207 : Nat.Prime 10348207 := by
  refine fastPratt 10348207 3 24 [2, 3, 11, 17, 23, 401] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime17 | exact ecPrime23 | exact ecPrime401

private theorem ecPrime373 : Nat.Prime 373 := by norm_num

private theorem ecPrime2089 : Nat.Prime 2089 := by norm_num

private theorem ecPrime38351 : Nat.Prime 38351 := by norm_num

private theorem ecPrime5768297209 : Nat.Prime 5768297209 := by
  refine fastPratt 5768297209 14 33 [2, 2, 2, 3, 3, 2089, 38351] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2089 | exact ecPrime38351

private theorem ecPrime12909449153743 : Nat.Prime 12909449153743 := by
  refine fastPratt 12909449153743 5 44 [2, 3, 373, 5768297209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime373 | exact ecPrime5768297209

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime599 : Nat.Prime 599 := by norm_num

private theorem ecPrime7621 : Nat.Prime 7621 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime99643 : Nat.Prime 99643 := by norm_num

private theorem ecPrime1951854271931941304887171 : Nat.Prime 1951854271931941304887171 := by
  refine blsCheck 1951854271931941304887171 1860955476065888684533691 149915882790 126897077783 86 126897077782 38 [2, 3, 3, 5, 73, 229, 99643] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime73 | exact ecPrime229 | exact ecPrime99643

private theorem ecPrime9383020529289784032143963523266137505612651136212249329387181 : Nat.Prime 9383020529289784032143963523266137505612651136212249329387181 := by
  refine partialOrder 9383020529289784032143963523266137505612651136212249329387181 7043936280861521566399643880079934316990639800816870640498810 152023331973339778276051230552020 107 [2, 2, 5, 7, 73, 7621, 1951854271931941304887171] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime73 | exact ecPrime7621 | exact ecPrime1951854271931941304887171

private theorem ecPrime12253772362002535592593986379464483689179601741855409469516995336132181 : Nat.Prime 12253772362002535592593986379464483689179601741855409469516995336132181 := by
  refine fastPratt 12253772362002535592593986379464483689179601741855409469516995336132181 2 233 [2, 2, 3, 5, 7, 29, 179, 599, 9383020529289784032143963523266137505612651136212249329387181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime29 | exact ecPrime179 | exact ecPrime599 | exact ecPrime9383020529289784032143963523266137505612651136212249329387181

private theorem ecPrime4001324079221935308857560149405923320085618228672052725364584994426629131939263056505182651623724987 : Nat.Prime 4001324079221935308857560149405923320085618228672052725364584994426629131939263056505182651623724987 := by
  refine fastPratt 4001324079221935308857560149405923320085618228672052725364584994426629131939263056505182651623724987 2 331 [2, 509, 2401117, 10348207, 12909449153743, 12253772362002535592593986379464483689179601741855409469516995336132181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime509 | exact ecPrime2401117 | exact ecPrime10348207 | exact ecPrime12909449153743 | exact ecPrime12253772362002535592593986379464483689179601741855409469516995336132181

public theorem primeLeaf : Nat.Prime 4001324079221935308857560149405923320085618228672052725364584994426629131939263056505182651623724987 := ecPrime4001324079221935308857560149405923320085618228672052725364584994426629131939263056505182651623724987

end TailCertificate.DNew.P0189F1

public theorem TailCertificate.DNew.prime_4001324079221935308857560149405923320085618228672052725364584994426629131939263056505182651623724987 : Nat.Prime 4001324079221935308857560149405923320085618228672052725364584994426629131939263056505182651623724987 := TailCertificate.DNew.P0189F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4001324079221935308857560149405923320085618228672052725364584994426629131939263056505182651623724987

