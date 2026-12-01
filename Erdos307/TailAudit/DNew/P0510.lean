module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0510F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime809 : Nat.Prime 809 := by norm_num

private theorem ecPrime1289 : Nat.Prime 1289 := by norm_num

private theorem ecPrime448404431 : Nat.Prime 448404431 := by
  refine fastPratt 448404431 13 29 [2, 5, 43, 809, 1289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime43 | exact ecPrime809 | exact ecPrime1289

private theorem ecPrime896808863 : Nat.Prime 896808863 := by
  refine fastPratt 896808863 5 30 [2, 448404431] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime448404431

public theorem primeLeaf : Nat.Prime 896808863 := ecPrime896808863

end TailCertificate.DNew.P0510F0

public theorem TailCertificate.DNew.prime_896808863 : Nat.Prime 896808863 := TailCertificate.DNew.P0510F0.primeLeaf

#print axioms TailCertificate.DNew.prime_896808863


namespace TailCertificate.DNew.P0510F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime2789 : Nat.Prime 2789 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime1447 : Nat.Prime 1447 := by norm_num

private theorem ecPrime4115269 : Nat.Prime 4115269 := by
  refine fastPratt 4115269 2 22 [2, 2, 3, 3, 79, 1447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime79 | exact ecPrime1447

private theorem ecPrime419757439 : Nat.Prime 419757439 := by
  refine fastPratt 419757439 21 29 [2, 3, 17, 4115269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime4115269

private theorem ecPrime2341406994743 : Nat.Prime 2341406994743 := by
  refine fastPratt 2341406994743 5 42 [2, 2789, 419757439] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2789 | exact ecPrime419757439

private theorem ecPrime1364039981243084855765514373947345729191 : Nat.Prime 1364039981243084855765514373947345729191 := by
  refine blsCheck 1364039981243084855765514373947345729191 1147299231836613140451716533445069315793 9327720599727110830 6319272411119061043 15 6319272411119061042 64 [2, 5, 31, 71, 181, 2341406994743] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime71 | exact ecPrime181 | exact ecPrime2341406994743

public theorem primeLeaf : Nat.Prime 1364039981243084855765514373947345729191 := ecPrime1364039981243084855765514373947345729191

end TailCertificate.DNew.P0510F1

public theorem TailCertificate.DNew.prime_1364039981243084855765514373947345729191 : Nat.Prime 1364039981243084855765514373947345729191 := TailCertificate.DNew.P0510F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1364039981243084855765514373947345729191


namespace TailCertificate.DNew.P0510F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime3533 : Nat.Prime 3533 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime58211 : Nat.Prime 58211 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime16231 : Nat.Prime 16231 := by norm_num

private theorem ecPrime107481683 : Nat.Prime 107481683 := by
  refine fastPratt 107481683 2 27 [2, 7, 11, 43, 16231] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime43 | exact ecPrime16231

private theorem ecPrime4691145536219 : Nat.Prime 4691145536219 := by
  refine fastPratt 4691145536219 2 43 [2, 139, 157, 107481683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime139 | exact ecPrime157 | exact ecPrime107481683

private theorem ecPrime2176691528805617 : Nat.Prime 2176691528805617 := by
  refine fastPratt 2176691528805617 3 51 [2, 2, 2, 2, 29, 4691145536219] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime4691145536219

private theorem ecPrime3801221717499113135611 : Nat.Prime 3801221717499113135611 := by
  refine fastPratt 3801221717499113135611 10 72 [2, 3, 5, 58211, 2176691528805617] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime58211 | exact ecPrime2176691528805617

private theorem ecPrime2554420994159404027130593 : Nat.Prime 2554420994159404027130593 := by
  refine fastPratt 2554420994159404027130593 5 82 [2, 2, 2, 2, 2, 3, 7, 3801221717499113135611] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime3801221717499113135611

private theorem ecPrime43795173917681216902599417585968547450693614790473583877846253 : Nat.Prime 43795173917681216902599417585968547450693614790473583877846253 := by
  refine partialOrder 43795173917681216902599417585968547450693614790473583877846253 36318644271275219503889657072495638938727412597198645687279496 63821039155794635372607094045091716 116 [2, 2, 7, 23, 79, 139, 3533, 2554420994159404027130593] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime23 | exact ecPrime79 | exact ecPrime139 | exact ecPrime3533 | exact ecPrime2554420994159404027130593

public theorem primeLeaf : Nat.Prime 43795173917681216902599417585968547450693614790473583877846253 := ecPrime43795173917681216902599417585968547450693614790473583877846253

end TailCertificate.DNew.P0510F2

public theorem TailCertificate.DNew.prime_43795173917681216902599417585968547450693614790473583877846253 : Nat.Prime 43795173917681216902599417585968547450693614790473583877846253 := TailCertificate.DNew.P0510F2.primeLeaf

#print axioms TailCertificate.DNew.prime_43795173917681216902599417585968547450693614790473583877846253

