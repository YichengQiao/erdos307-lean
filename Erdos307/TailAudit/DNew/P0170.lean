module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0170F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime3206939 : Nat.Prime 3206939 := by
  refine fastPratt 3206939 2 22 [2, 7, 37, 41, 151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime37 | exact ecPrime41 | exact ecPrime151

public theorem primeLeaf : Nat.Prime 3206939 := ecPrime3206939

end TailCertificate.DNew.P0170F0

public theorem TailCertificate.DNew.prime_3206939 : Nat.Prime 3206939 := TailCertificate.DNew.P0170F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3206939


namespace TailCertificate.DNew.P0170F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime180247 : Nat.Prime 180247 := by norm_num

private theorem ecPrime965818809943264355701998191 : Nat.Prime 965818809943264355701998191 := by
  refine blsCheck 965818809943264355701998191 480566685145234863064026556 13087734670 5073514857 5638540 5073514856 34 [2, 5, 53, 137, 180247] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime53 | exact ecPrime137 | exact ecPrime180247

public theorem primeLeaf : Nat.Prime 965818809943264355701998191 := ecPrime965818809943264355701998191

end TailCertificate.DNew.P0170F1

public theorem TailCertificate.DNew.prime_965818809943264355701998191 : Nat.Prime 965818809943264355701998191 := TailCertificate.DNew.P0170F1.primeLeaf

#print axioms TailCertificate.DNew.prime_965818809943264355701998191


namespace TailCertificate.DNew.P0170F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime409 : Nat.Prime 409 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1201 : Nat.Prime 1201 := by norm_num

private theorem ecPrime49991 : Nat.Prime 49991 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime181292203 : Nat.Prime 181292203 := by
  refine fastPratt 181292203 11 28 [2, 3, 3, 3, 7, 13, 79, 467] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime79 | exact ecPrime467

private theorem ecPrime152384920838188823 : Nat.Prime 152384920838188823 := by
  refine fastPratt 152384920838188823 5 58 [2, 7, 1201, 49991, 181292203] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1201 | exact ecPrime49991 | exact ecPrime181292203

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime168719 : Nat.Prime 168719 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime12583 : Nat.Prime 12583 := by norm_num

private theorem ecPrime12205511 : Nat.Prime 12205511 := by
  refine fastPratt 12205511 13 24 [2, 5, 97, 12583] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime97 | exact ecPrime12583

private theorem ecPrime97644089 : Nat.Prime 97644089 := by
  refine fastPratt 97644089 3 27 [2, 2, 2, 12205511] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime12205511

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime815669 : Nat.Prime 815669 := by norm_num

private theorem ecPrime1771633069 : Nat.Prime 1771633069 := by
  refine fastPratt 1771633069 2 31 [2, 2, 3, 181, 815669] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime181 | exact ecPrime815669

private theorem ecPrime6386860378511836320058405702155504021051599 : Nat.Prime 6386860378511836320058405702155504021051599 := by
  refine blsCheck 6386860378511836320058405702155504021051599 3565780543218175593741057587445317665288535 4497726923684257666 1751476475708180249 315719 1751476475708180248 62 [2, 13, 97644089, 1771633069] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime97644089 | exact ecPrime1771633069

private theorem ecPrime27961167697053090111553923367324913883010677177658589 : Nat.Prime 27961167697053090111553923367324913883010677177658589 := by
  refine fastPratt 27961167697053090111553923367324913883010677177658589 2 175 [2, 2, 13, 499, 168719, 6386860378511836320058405702155504021051599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime499 | exact ecPrime168719 | exact ecPrime6386860378511836320058405702155504021051599

private theorem ecPrime348311824728069828691078020280395092139286930642275723543533027939210657382011 : Nat.Prime 348311824728069828691078020280395092139286930642275723543533027939210657382011 := by
  refine fastPratt 348311824728069828691078020280395092139286930642275723543533027939210657382011 2 258 [2, 5, 11, 23, 79, 409, 152384920838188823, 27961167697053090111553923367324913883010677177658589] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime23 | exact ecPrime79 | exact ecPrime409 | exact ecPrime152384920838188823 | exact ecPrime27961167697053090111553923367324913883010677177658589

public theorem primeLeaf : Nat.Prime 348311824728069828691078020280395092139286930642275723543533027939210657382011 := ecPrime348311824728069828691078020280395092139286930642275723543533027939210657382011

end TailCertificate.DNew.P0170F2

public theorem TailCertificate.DNew.prime_348311824728069828691078020280395092139286930642275723543533027939210657382011 : Nat.Prime 348311824728069828691078020280395092139286930642275723543533027939210657382011 := TailCertificate.DNew.P0170F2.primeLeaf

#print axioms TailCertificate.DNew.prime_348311824728069828691078020280395092139286930642275723543533027939210657382011

