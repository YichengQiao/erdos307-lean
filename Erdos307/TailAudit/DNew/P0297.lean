module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0297F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime12253 : Nat.Prime 12253 := by norm_num

private theorem ecPrime85147 : Nat.Prime 85147 := by norm_num

private theorem ecPrime1362353 : Nat.Prime 1362353 := by
  refine fastPratt 1362353 3 21 [2, 2, 2, 2, 85147] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime85147

private theorem ecPrime33385822619 : Nat.Prime 33385822619 := by
  refine fastPratt 33385822619 2 35 [2, 12253, 1362353] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime12253 | exact ecPrime1362353

private theorem ecPrime513032591305196821 : Nat.Prime 513032591305196821 := by
  refine fastPratt 513032591305196821 2 59 [2, 2, 3, 3, 3, 5, 11, 13, 199, 33385822619] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime13 | exact ecPrime199 | exact ecPrime33385822619

public theorem primeLeaf : Nat.Prime 513032591305196821 := ecPrime513032591305196821

end TailCertificate.DNew.P0297F0

public theorem TailCertificate.DNew.prime_513032591305196821 : Nat.Prime 513032591305196821 := TailCertificate.DNew.P0297F0.primeLeaf

#print axioms TailCertificate.DNew.prime_513032591305196821


namespace TailCertificate.DNew.P0297F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime2383 : Nat.Prime 2383 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1319 : Nat.Prime 1319 := by norm_num

private theorem ecPrime4751 : Nat.Prime 4751 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime857 : Nat.Prime 857 := by norm_num

private theorem ecPrime24385079 : Nat.Prime 24385079 := by
  refine fastPratt 24385079 11 25 [2, 41, 347, 857] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime347 | exact ecPrime857

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime10301 : Nat.Prime 10301 := by norm_num

private theorem ecPrime600169 : Nat.Prime 600169 := by norm_num

private theorem ecPrime38410817 : Nat.Prime 38410817 := by
  refine fastPratt 38410817 3 26 [2, 2, 2, 2, 2, 2, 600169] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime600169

private theorem ecPrime3337870651435813 : Nat.Prime 3337870651435813 := by
  refine fastPratt 3337870651435813 5 52 [2, 2, 3, 19, 37, 10301, 38410817] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime37 | exact ecPrime10301 | exact ecPrime38410817

private theorem ecPrime173569273874662277 : Nat.Prime 173569273874662277 := by
  refine fastPratt 173569273874662277 2 58 [2, 2, 13, 3337870651435813] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime3337870651435813

private theorem ecPrime42325004554062757229648831 : Nat.Prime 42325004554062757229648831 := by
  refine fastPratt 42325004554062757229648831 13 86 [2, 5, 24385079, 173569273874662277] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime24385079 | exact ecPrime173569273874662277

private theorem ecPrime44559070325842547749653665198780953 : Nat.Prime 44559070325842547749653665198780953 := by
  refine fastPratt 44559070325842547749653665198780953 5 116 [2, 2, 2, 3, 7, 1319, 4751, 42325004554062757229648831] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1319 | exact ecPrime4751 | exact ecPrime42325004554062757229648831

private theorem ecPrime373768611344419425331734888273806438716481 : Nat.Prime 373768611344419425331734888273806438716481 := by
  refine fastPratt 373768611344419425331734888273806438716481 6 139 [2, 2, 2, 2, 2, 2, 5, 11, 2383, 44559070325842547749653665198780953] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime2383 | exact ecPrime44559070325842547749653665198780953

private theorem ecPrime899287278894673137348154141186778291551853287 : Nat.Prime 899287278894673137348154141186778291551853287 := by
  refine fastPratt 899287278894673137348154141186778291551853287 3 150 [2, 3, 401, 373768611344419425331734888273806438716481] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime401 | exact ecPrime373768611344419425331734888273806438716481

public theorem primeLeaf : Nat.Prime 899287278894673137348154141186778291551853287 := ecPrime899287278894673137348154141186778291551853287

end TailCertificate.DNew.P0297F1

public theorem TailCertificate.DNew.prime_899287278894673137348154141186778291551853287 : Nat.Prime 899287278894673137348154141186778291551853287 := TailCertificate.DNew.P0297F1.primeLeaf

#print axioms TailCertificate.DNew.prime_899287278894673137348154141186778291551853287


namespace TailCertificate.DNew.P0297F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime8093 : Nat.Prime 8093 := by norm_num

private theorem ecPrime574283 : Nat.Prime 574283 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime84653 : Nat.Prime 84653 := by norm_num

private theorem ecPrime25565207 : Nat.Prime 25565207 := by
  refine fastPratt 25565207 5 25 [2, 151, 84653] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime151 | exact ecPrime84653

private theorem ecPrime10053520631483119317590938718382924211 : Nat.Prime 10053520631483119317590938718382924211 := by
  refine blsCheck 10053520631483119317590938718382924211 9363727195048751325215920943883319986 54905628117690 29387839138919 3334912511 29387839138918 46 [2, 3, 3, 5, 7, 7, 487, 25565207] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime487 | exact ecPrime25565207

private theorem ecPrime560705634569273922817698907759843839572875383709 : Nat.Prime 560705634569273922817698907759843839572875383709 := by
  refine fastPratt 560705634569273922817698907759843839572875383709 10 159 [2, 2, 3, 8093, 574283, 10053520631483119317590938718382924211] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime8093 | exact ecPrime574283 | exact ecPrime10053520631483119317590938718382924211

public theorem primeLeaf : Nat.Prime 560705634569273922817698907759843839572875383709 := ecPrime560705634569273922817698907759843839572875383709

end TailCertificate.DNew.P0297F2

public theorem TailCertificate.DNew.prime_560705634569273922817698907759843839572875383709 : Nat.Prime 560705634569273922817698907759843839572875383709 := TailCertificate.DNew.P0297F2.primeLeaf

#print axioms TailCertificate.DNew.prime_560705634569273922817698907759843839572875383709

