module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3515F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime1693 : Nat.Prime 1693 := by norm_num

private theorem ecPrime42299 : Nat.Prime 42299 := by norm_num

private theorem ecPrime655824591707 : Nat.Prime 655824591707 := by
  refine fastPratt 655824591707 2 40 [2, 19, 241, 1693, 42299] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime241 | exact ecPrime1693 | exact ecPrime42299

public theorem primeLeaf : Nat.Prime 655824591707 := ecPrime655824591707

end TailCertificate.DNew.P3515F0

public theorem TailCertificate.DNew.prime_655824591707 : Nat.Prime 655824591707 := TailCertificate.DNew.P3515F0.primeLeaf

#print axioms TailCertificate.DNew.prime_655824591707


namespace TailCertificate.DNew.P3515F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime249257 : Nat.Prime 249257 := by norm_num

private theorem ecPrime382038488263878473465029789 : Nat.Prime 382038488263878473465029789 := by
  refine blsCheck 382038488263878473465029789 240868314561589675015583761 2030946036 1205670115 92621188 1205670114 31 [2, 2, 3, 7, 97, 249257] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime97 | exact ecPrime249257

public theorem primeLeaf : Nat.Prime 382038488263878473465029789 := ecPrime382038488263878473465029789

end TailCertificate.DNew.P3515F1

public theorem TailCertificate.DNew.prime_382038488263878473465029789 : Nat.Prime 382038488263878473465029789 := TailCertificate.DNew.P3515F1.primeLeaf

#print axioms TailCertificate.DNew.prime_382038488263878473465029789


namespace TailCertificate.DNew.P3515F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime20347 : Nat.Prime 20347 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime4889 : Nat.Prime 4889 := by norm_num

private theorem ecPrime476219 : Nat.Prime 476219 := by norm_num

private theorem ecPrime27938816293 : Nat.Prime 27938816293 := by
  refine fastPratt 27938816293 5 35 [2, 2, 3, 4889, 476219] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4889 | exact ecPrime476219

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3821 : Nat.Prime 3821 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime1153 : Nat.Prime 1153 := by norm_num

private theorem ecPrime27810361 : Nat.Prime 27810361 := by
  refine fastPratt 27810361 7 25 [2, 2, 2, 3, 3, 5, 67, 1153] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime67 | exact ecPrime1153

private theorem ecPrime17798631041 : Nat.Prime 17798631041 := by
  refine fastPratt 17798631041 3 35 [2, 2, 2, 2, 2, 2, 2, 5, 27810361] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime27810361

private theorem ecPrime106791786247 : Nat.Prime 106791786247 := by
  refine fastPratt 106791786247 3 37 [2, 3, 17798631041] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17798631041

private theorem ecPrime12241542457493611 : Nat.Prime 12241542457493611 := by
  refine fastPratt 12241542457493611 2 54 [2, 3, 5, 3821, 106791786247] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime3821 | exact ecPrime106791786247

private theorem ecPrime146898509489923333 : Nat.Prime 146898509489923333 := by
  refine fastPratt 146898509489923333 6 58 [2, 2, 3, 12241542457493611] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime12241542457493611

private theorem ecPrime78057136646592914006713242547750999654827716489568951268668794608632809 : Nat.Prime 78057136646592914006713242547750999654827716489568951268668794608632809 := by
  refine partialOrder 78057136646592914006713242547750999654827716489568951268668794608632809 67514676768532912074791442406262447293360204923206126354114854312075353 22792218457342780196940195403174070648 125 [2, 2, 2, 109, 313, 20347, 27938816293, 146898509489923333] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime109 | exact ecPrime313 | exact ecPrime20347 | exact ecPrime27938816293 | exact ecPrime146898509489923333

public theorem primeLeaf : Nat.Prime 78057136646592914006713242547750999654827716489568951268668794608632809 := ecPrime78057136646592914006713242547750999654827716489568951268668794608632809

end TailCertificate.DNew.P3515F2

public theorem TailCertificate.DNew.prime_78057136646592914006713242547750999654827716489568951268668794608632809 : Nat.Prime 78057136646592914006713242547750999654827716489568951268668794608632809 := TailCertificate.DNew.P3515F2.primeLeaf

#print axioms TailCertificate.DNew.prime_78057136646592914006713242547750999654827716489568951268668794608632809

