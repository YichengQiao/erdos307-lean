module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3675F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime829 : Nat.Prime 829 := by norm_num

private theorem ecPrime442157 : Nat.Prime 442157 := by norm_num

private theorem ecPrime20210287919000868237258847 : Nat.Prime 20210287919000868237258847 := by
  refine blsCheck 20210287919000868237258847 14782820496871213353336800 1009473613362 840621649105 19 840621649104 40 [2, 3, 3, 3, 3, 17, 829, 442157] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime829 | exact ecPrime442157

public theorem primeLeaf : Nat.Prime 20210287919000868237258847 := ecPrime20210287919000868237258847

end TailCertificate.DNew.P3675F0

public theorem TailCertificate.DNew.prime_20210287919000868237258847 : Nat.Prime 20210287919000868237258847 := TailCertificate.DNew.P3675F0.primeLeaf

#print axioms TailCertificate.DNew.prime_20210287919000868237258847


namespace TailCertificate.DNew.P3675F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime17431 : Nat.Prime 17431 := by norm_num

private theorem ecPrime133657 : Nat.Prime 133657 := by norm_num

private theorem ecPrime4544339 : Nat.Prime 4544339 := by
  refine fastPratt 4544339 6 23 [2, 17, 133657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime133657

private theorem ecPrime5386441371413 : Nat.Prime 5386441371413 := by
  refine fastPratt 5386441371413 2 43 [2, 2, 17, 17431, 4544339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime17431 | exact ecPrime4544339

private theorem ecPrime129274592913913 : Nat.Prime 129274592913913 := by
  refine fastPratt 129274592913913 5 47 [2, 2, 2, 3, 5386441371413] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5386441371413

private theorem ecPrime542709908099851950460361279469152329357123 : Nat.Prime 542709908099851950460361279469152329357123 := by
  refine blsCheck 542709908099851950460361279469152329357123 61351073083241747908471436067349998713685 6980828017351302 1870515643687003 11136632104 1870515643687002 53 [2, 3, 3, 3, 129274592913913] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime129274592913913

public theorem primeLeaf : Nat.Prime 542709908099851950460361279469152329357123 := ecPrime542709908099851950460361279469152329357123

end TailCertificate.DNew.P3675F1

public theorem TailCertificate.DNew.prime_542709908099851950460361279469152329357123 : Nat.Prime 542709908099851950460361279469152329357123 := TailCertificate.DNew.P3675F1.primeLeaf

#print axioms TailCertificate.DNew.prime_542709908099851950460361279469152329357123


namespace TailCertificate.DNew.P3675F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime557 : Nat.Prime 557 := by norm_num

private theorem ecPrime2663 : Nat.Prime 2663 := by norm_num

private theorem ecPrime152879 : Nat.Prime 152879 := by norm_num

private theorem ecPrime3669097 : Nat.Prime 3669097 := by
  refine fastPratt 3669097 5 22 [2, 2, 2, 3, 152879] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime152879

private theorem ecPrime50250277001275031306900129922636955203879970321 : Nat.Prime 50250277001275031306900129922636955203879970321 := by
  refine blsCheck 50250277001275031306900129922636955203879970321 8284705065986121135610565670828551992214289488 46443175707570585360 30951650679135410417 23296712 30951650679135410416 66 [2, 2, 2, 2, 3, 5, 31, 31, 37, 557, 2663, 3669097] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime31 | exact ecPrime37 | exact ecPrime557 | exact ecPrime2663 | exact ecPrime3669097

public theorem primeLeaf : Nat.Prime 50250277001275031306900129922636955203879970321 := ecPrime50250277001275031306900129922636955203879970321

end TailCertificate.DNew.P3675F2

public theorem TailCertificate.DNew.prime_50250277001275031306900129922636955203879970321 : Nat.Prime 50250277001275031306900129922636955203879970321 := TailCertificate.DNew.P3675F2.primeLeaf

#print axioms TailCertificate.DNew.prime_50250277001275031306900129922636955203879970321

