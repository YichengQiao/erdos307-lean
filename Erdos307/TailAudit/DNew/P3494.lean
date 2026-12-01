module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3494F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime434743 : Nat.Prime 434743 := by norm_num

private theorem ecPrime1738973 : Nat.Prime 1738973 := by
  refine fastPratt 1738973 2 21 [2, 2, 434743] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime434743

public theorem primeLeaf : Nat.Prime 1738973 := ecPrime1738973

end TailCertificate.DNew.P3494F0

public theorem TailCertificate.DNew.prime_1738973 : Nat.Prime 1738973 := TailCertificate.DNew.P3494F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1738973


namespace TailCertificate.DNew.P3494F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime7841 : Nat.Prime 7841 := by norm_num

private theorem ecPrime40459561 : Nat.Prime 40459561 := by
  refine fastPratt 40459561 17 26 [2, 2, 2, 3, 5, 43, 7841] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime43 | exact ecPrime7841

private theorem ecPrime35685332803 : Nat.Prime 35685332803 := by
  refine fastPratt 35685332803 2 36 [2, 3, 3, 7, 7, 40459561] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime40459561

private theorem ecPrime5049931557627544107375631 : Nat.Prime 5049931557627544107375631 := by
  refine partialOrder 5049931557627544107375631 209565506947355502788862 3211679952270 42 [2, 3, 3, 5, 35685332803] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime35685332803

public theorem primeLeaf : Nat.Prime 5049931557627544107375631 := ecPrime5049931557627544107375631

end TailCertificate.DNew.P3494F1

public theorem TailCertificate.DNew.prime_5049931557627544107375631 : Nat.Prime 5049931557627544107375631 := TailCertificate.DNew.P3494F1.primeLeaf

#print axioms TailCertificate.DNew.prime_5049931557627544107375631


namespace TailCertificate.DNew.P3494F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime7243 : Nat.Prime 7243 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime503 : Nat.Prime 503 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime9787 : Nat.Prime 9787 := by norm_num

private theorem ecPrime10256777 : Nat.Prime 10256777 := by
  refine fastPratt 10256777 3 24 [2, 2, 2, 131, 9787] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime131 | exact ecPrime9787

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime1901 : Nat.Prime 1901 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13411 : Nat.Prime 13411 := by norm_num

private theorem ecPrime13276891 : Nat.Prime 13276891 := by
  refine fastPratt 13276891 2 24 [2, 3, 3, 5, 11, 13411] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime13411

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime5351 : Nat.Prime 5351 := by norm_num

private theorem ecPrime37907 : Nat.Prime 37907 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime56569 : Nat.Prime 56569 := by norm_num

private theorem ecPrime335001619 : Nat.Prime 335001619 := by
  refine fastPratt 335001619 3 29 [2, 3, 3, 7, 47, 56569] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime47 | exact ecPrime56569

private theorem ecPrime76193438228599 : Nat.Prime 76193438228599 := by
  refine fastPratt 76193438228599 3 47 [2, 3, 37907, 335001619] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37907 | exact ecPrime335001619

private theorem ecPrime658815032684744994402522349185847702067850267046583 : Nat.Prime 658815032684744994402522349185847702067850267046583 := by
  refine blsCheck 658815032684744994402522349185847702067850267046583 142517761216299060124880383514198935953188257752581 19145297268483590906542 7308433106517237762287 1797377 7308433106517237762286 75 [2, 53, 443, 5351, 76193438228599] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime443 | exact ecPrime5351 | exact ecPrime76193438228599

private theorem ecPrime94181423788243372402313060522915965271192258638272170480493602593 : Nat.Prime 94181423788243372402313060522915965271192258638272170480493602593 := by
  refine fastPratt 94181423788243372402313060522915965271192258638272170480493602593 5 216 [2, 2, 2, 2, 2, 3, 59, 1901, 13276891, 658815032684744994402522349185847702067850267046583] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime1901 | exact ecPrime13276891 | exact ecPrime658815032684744994402522349185847702067850267046583

private theorem ecPrime34012784697728848809463057771640756606983259573673453204118325813967631414811 : Nat.Prime 34012784697728848809463057771640756606983259573673453204118325813967631414811 := by
  refine fastPratt 34012784697728848809463057771640756606983259573673453204118325813967631414811 2 255 [2, 5, 7, 503, 10256777, 94181423788243372402313060522915965271192258638272170480493602593] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime503 | exact ecPrime10256777 | exact ecPrime94181423788243372402313060522915965271192258638272170480493602593

private theorem ecPrime71442833874038515058812868957598260030270127236713878251654419822464590757868061171 : Nat.Prime 71442833874038515058812868957598260030270127236713878251654419822464590757868061171 := by
  refine fastPratt 71442833874038515058812868957598260030270127236713878251654419822464590757868061171 2 276 [2, 5, 29, 7243, 34012784697728848809463057771640756606983259573673453204118325813967631414811] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29 | exact ecPrime7243 | exact ecPrime34012784697728848809463057771640756606983259573673453204118325813967631414811

public theorem primeLeaf : Nat.Prime 71442833874038515058812868957598260030270127236713878251654419822464590757868061171 := ecPrime71442833874038515058812868957598260030270127236713878251654419822464590757868061171

end TailCertificate.DNew.P3494F2

public theorem TailCertificate.DNew.prime_71442833874038515058812868957598260030270127236713878251654419822464590757868061171 : Nat.Prime 71442833874038515058812868957598260030270127236713878251654419822464590757868061171 := TailCertificate.DNew.P3494F2.primeLeaf

#print axioms TailCertificate.DNew.prime_71442833874038515058812868957598260030270127236713878251654419822464590757868061171

