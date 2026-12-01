module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1104F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime379 : Nat.Prime 379 := by norm_num

private theorem ecPrime1903339 : Nat.Prime 1903339 := by
  refine fastPratt 1903339 2 21 [2, 3, 3, 3, 3, 31, 379] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime379

private theorem ecPrime67176942539925234449 : Nat.Prime 67176942539925234449 := by
  refine partialOrder 67176942539925234449 27696048090508356133 816060402928 40 [2, 2, 2, 2, 127, 211, 1903339] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime127 | exact ecPrime211 | exact ecPrime1903339

public theorem primeLeaf : Nat.Prime 67176942539925234449 := ecPrime67176942539925234449

end TailCertificate.DNew.P1104F0

public theorem TailCertificate.DNew.prime_67176942539925234449 : Nat.Prime 67176942539925234449 := TailCertificate.DNew.P1104F0.primeLeaf

#print axioms TailCertificate.DNew.prime_67176942539925234449


namespace TailCertificate.DNew.P1104F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime391351 : Nat.Prime 391351 := by norm_num

private theorem ecPrime3721748011 : Nat.Prime 3721748011 := by
  refine fastPratt 3721748011 3 32 [2, 3, 5, 317, 391351] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime317 | exact ecPrime391351

private theorem ecPrime65385097346899364289895497857517229111 : Nat.Prime 65385097346899364289895497857517229111 := by
  refine blsCheck 65385097346899364289895497857517229111 56985477858511016019115790522817006309 28917982045470 21989858042303 78188486613 21989858042302 45 [2, 3, 5, 7, 37, 3721748011] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime37 | exact ecPrime3721748011

public theorem primeLeaf : Nat.Prime 65385097346899364289895497857517229111 := ecPrime65385097346899364289895497857517229111

end TailCertificate.DNew.P1104F1

public theorem TailCertificate.DNew.prime_65385097346899364289895497857517229111 : Nat.Prime 65385097346899364289895497857517229111 := TailCertificate.DNew.P1104F1.primeLeaf

#print axioms TailCertificate.DNew.prime_65385097346899364289895497857517229111


namespace TailCertificate.DNew.P1104F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime328067 : Nat.Prime 328067 := by norm_num

private theorem ecPrime613813 : Nat.Prime 613813 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3803 : Nat.Prime 3803 := by norm_num

private theorem ecPrime95087 : Nat.Prime 95087 := by norm_num

private theorem ecPrime10848475831 : Nat.Prime 10848475831 := by
  refine fastPratt 10848475831 7 34 [2, 3, 5, 3803, 95087] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime3803 | exact ecPrime95087

private theorem ecPrime359657679963136188150400668511693028114796219646207 : Nat.Prime 359657679963136188150400668511693028114796219646207 := by
  refine blsCheck 359657679963136188150400668511693028114796219646207 237084890384136862597929833745367150973414853211176 5727960870720215819101422 5510219659400136786275053 10 5510219659400136786275052 83 [2, 3, 19, 23, 328067, 613813, 10848475831] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime23 | exact ecPrime328067 | exact ecPrime613813 | exact ecPrime10848475831

public theorem primeLeaf : Nat.Prime 359657679963136188150400668511693028114796219646207 := ecPrime359657679963136188150400668511693028114796219646207

end TailCertificate.DNew.P1104F2

public theorem TailCertificate.DNew.prime_359657679963136188150400668511693028114796219646207 : Nat.Prime 359657679963136188150400668511693028114796219646207 := TailCertificate.DNew.P1104F2.primeLeaf

#print axioms TailCertificate.DNew.prime_359657679963136188150400668511693028114796219646207

