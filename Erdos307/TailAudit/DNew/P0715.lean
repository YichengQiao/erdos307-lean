module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0715F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime99581 : Nat.Prime 99581 := by norm_num

private theorem ecPrime1637908289 : Nat.Prime 1637908289 := by
  refine fastPratt 1637908289 3 31 [2, 2, 2, 2, 2, 2, 257, 99581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime257 | exact ecPrime99581

public theorem primeLeaf : Nat.Prime 1637908289 := ecPrime1637908289

end TailCertificate.DNew.P0715F0

public theorem TailCertificate.DNew.prime_1637908289 : Nat.Prime 1637908289 := TailCertificate.DNew.P0715F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1637908289


namespace TailCertificate.DNew.P0715F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime46183 : Nat.Prime 46183 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime661 : Nat.Prime 661 := by norm_num

private theorem ecPrime13463 : Nat.Prime 13463 := by norm_num

private theorem ecPrime18427 : Nat.Prime 18427 := by norm_num

private theorem ecPrime4465488619 : Nat.Prime 4465488619 := by
  refine fastPratt 4465488619 2 33 [2, 3, 3, 13463, 18427] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13463 | exact ecPrime18427

private theorem ecPrime2066181584011301 : Nat.Prime 2066181584011301 := by
  refine fastPratt 2066181584011301 2 51 [2, 2, 5, 5, 7, 661, 4465488619] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime661 | exact ecPrime4465488619

private theorem ecPrime93573231576703799689 : Nat.Prime 93573231576703799689 := by
  refine fastPratt 93573231576703799689 7 67 [2, 2, 2, 3, 3, 17, 37, 2066181584011301] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime37 | exact ecPrime2066181584011301

private theorem ecPrime3137403594136417807832925163 : Nat.Prime 3137403594136417807832925163 := by
  refine fastPratt 3137403594136417807832925163 2 92 [2, 3, 11, 11, 46183, 93573231576703799689] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime46183 | exact ecPrime93573231576703799689

public theorem primeLeaf : Nat.Prime 3137403594136417807832925163 := ecPrime3137403594136417807832925163

end TailCertificate.DNew.P0715F1

public theorem TailCertificate.DNew.prime_3137403594136417807832925163 : Nat.Prime 3137403594136417807832925163 := TailCertificate.DNew.P0715F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3137403594136417807832925163


namespace TailCertificate.DNew.P0715F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1429 : Nat.Prime 1429 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime12143 : Nat.Prime 12143 := by norm_num

private theorem ecPrime2574317 : Nat.Prime 2574317 := by
  refine fastPratt 2574317 2 22 [2, 2, 53, 12143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime12143

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime479 : Nat.Prime 479 := by norm_num

private theorem ecPrime8609 : Nat.Prime 8609 := by norm_num

private theorem ecPrime123711331 : Nat.Prime 123711331 := by
  refine fastPratt 123711331 15 27 [2, 3, 5, 479, 8609] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime479 | exact ecPrime8609

private theorem ecPrime2658035234081739565969 : Nat.Prime 2658035234081739565969 := by
  refine partialOrder 2658035234081739565969 2380721330955399883851 421608216048 39 [2, 2, 2, 2, 3, 71, 123711331] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime123711331

private theorem ecPrime222337505304671401579093706790285522612891265969718881591663 : Nat.Prime 222337505304671401579093706790285522612891265969718881591663 := by
  refine blsCheck 222337505304671401579093706790285522612891265969718881591663 52143064149521199090259022289610579296940609860278755461383 29169278658813009996943806 24695047667775490536483977 261313200 24695047667775490536483976 85 [2, 3, 31, 59, 2658035234081739565969] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime59 | exact ecPrime2658035234081739565969

private theorem ecPrime96939152312836731088484856160564487859220591962797432373965069 : Nat.Prime 96939152312836731088484856160564487859220591962797432373965069 := by
  refine fastPratt 96939152312836731088484856160564487859220591962797432373965069 2 206 [2, 2, 109, 222337505304671401579093706790285522612891265969718881591663] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime109 | exact ecPrime222337505304671401579093706790285522612891265969718881591663

private theorem ecPrime9985078935874170901601388959101315978379714487715390622238545164929314477 : Nat.Prime 9985078935874170901601388959101315978379714487715390622238545164929314477 := by
  refine fastPratt 9985078935874170901601388959101315978379714487715390622238545164929314477 2 243 [2, 2, 7, 1429, 2574317, 96939152312836731088484856160564487859220591962797432373965069] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1429 | exact ecPrime2574317 | exact ecPrime96939152312836731088484856160564487859220591962797432373965069

public theorem primeLeaf : Nat.Prime 9985078935874170901601388959101315978379714487715390622238545164929314477 := ecPrime9985078935874170901601388959101315978379714487715390622238545164929314477

end TailCertificate.DNew.P0715F2

public theorem TailCertificate.DNew.prime_9985078935874170901601388959101315978379714487715390622238545164929314477 : Nat.Prime 9985078935874170901601388959101315978379714487715390622238545164929314477 := TailCertificate.DNew.P0715F2.primeLeaf

#print axioms TailCertificate.DNew.prime_9985078935874170901601388959101315978379714487715390622238545164929314477

