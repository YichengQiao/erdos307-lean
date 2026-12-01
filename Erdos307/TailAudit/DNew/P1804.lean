module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1804F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime13967 : Nat.Prime 13967 := by norm_num

private theorem ecPrime26839 : Nat.Prime 26839 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime2693 : Nat.Prime 2693 := by norm_num

private theorem ecPrime38201 : Nat.Prime 38201 := by norm_num

private theorem ecPrime41767368959 : Nat.Prime 41767368959 := by
  refine fastPratt 41767368959 7 36 [2, 7, 29, 2693, 38201] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime29 | exact ecPrime2693 | exact ecPrime38201

private theorem ecPrime4477881694330966111763 : Nat.Prime 4477881694330966111763 := by
  refine fastPratt 4477881694330966111763 2 72 [2, 11, 13, 13967, 26839, 41767368959] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime13967 | exact ecPrime26839 | exact ecPrime41767368959

private theorem ecPrime2400144588161397835904969 : Nat.Prime 2400144588161397835904969 := by
  refine fastPratt 2400144588161397835904969 3 81 [2, 2, 2, 67, 4477881694330966111763] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime4477881694330966111763

public theorem primeLeaf : Nat.Prime 2400144588161397835904969 := ecPrime2400144588161397835904969

end TailCertificate.DNew.P1804F0

public theorem TailCertificate.DNew.prime_2400144588161397835904969 : Nat.Prime 2400144588161397835904969 := TailCertificate.DNew.P1804F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2400144588161397835904969


namespace TailCertificate.DNew.P1804F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime4603 : Nat.Prime 4603 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime329083 : Nat.Prime 329083 := by norm_num

private theorem ecPrime3290831 : Nat.Prime 3290831 := by
  refine fastPratt 3290831 11 22 [2, 5, 329083] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime329083

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime811 : Nat.Prime 811 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime9551 : Nat.Prime 9551 := by norm_num

private theorem ecPrime2349547 : Nat.Prime 2349547 := by
  refine fastPratt 2349547 2 22 [2, 3, 41, 9551] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime9551

private theorem ecPrime144816678893 : Nat.Prime 144816678893 := by
  refine fastPratt 144816678893 2 38 [2, 2, 19, 811, 2349547] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime811 | exact ecPrime2349547

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime11317 : Nat.Prime 11317 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime4219 : Nat.Prime 4219 := by norm_num

private theorem ecPrime186327917 : Nat.Prime 186327917 := by
  refine fastPratt 186327917 2 28 [2, 2, 61, 181, 4219] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime181 | exact ecPrime4219

private theorem ecPrime37956114660403 : Nat.Prime 37956114660403 := by
  refine fastPratt 37956114660403 2 46 [2, 3, 3, 11317, 186327917] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11317 | exact ecPrime186327917

private theorem ecPrime44180917464709093 : Nat.Prime 44180917464709093 := by
  refine fastPratt 44180917464709093 2 56 [2, 2, 3, 97, 37956114660403] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime97 | exact ecPrime37956114660403

private theorem ecPrime36879400074979671650395776617984152058220586151618118052560002951134349923119788693 : Nat.Prime 36879400074979671650395776617984152058220586151618118052560002951134349923119788693 := by
  refine blsCheck 36879400074979671650395776617984152058220586151618118052560002951134349923119788693 5810885255433342093642447896556360877502520043263405861175657160256648390199850961 3958373247070443044163787621065607172 2064520919077771518643525934852802369 2353695961 2064520919077771518643525934852802368 122 [2, 2, 47, 3290831, 144816678893, 44180917464709093] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime3290831 | exact ecPrime144816678893 | exact ecPrime44180917464709093

private theorem ecPrime286547922984181851488230730496116815647694036398356157204336074769912544631051213853347753 : Nat.Prime 286547922984181851488230730496116815647694036398356157204336074769912544631051213853347753 := by
  refine fastPratt 286547922984181851488230730496116815647694036398356157204336074769912544631051213853347753 3 298 [2, 2, 2, 211, 4603, 36879400074979671650395776617984152058220586151618118052560002951134349923119788693] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime211 | exact ecPrime4603 | exact ecPrime36879400074979671650395776617984152058220586151618118052560002951134349923119788693

public theorem primeLeaf : Nat.Prime 286547922984181851488230730496116815647694036398356157204336074769912544631051213853347753 := ecPrime286547922984181851488230730496116815647694036398356157204336074769912544631051213853347753

end TailCertificate.DNew.P1804F1

public theorem TailCertificate.DNew.prime_286547922984181851488230730496116815647694036398356157204336074769912544631051213853347753 : Nat.Prime 286547922984181851488230730496116815647694036398356157204336074769912544631051213853347753 := TailCertificate.DNew.P1804F1.primeLeaf

#print axioms TailCertificate.DNew.prime_286547922984181851488230730496116815647694036398356157204336074769912544631051213853347753

