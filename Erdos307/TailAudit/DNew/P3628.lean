module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3628F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1049 : Nat.Prime 1049 := by norm_num

private theorem ecPrime1145509 : Nat.Prime 1145509 := by
  refine fastPratt 1145509 10 21 [2, 2, 3, 7, 13, 1049] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime1049

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime28657 : Nat.Prime 28657 := by norm_num

private theorem ecPrime22639031 : Nat.Prime 22639031 := by
  refine fastPratt 22639031 7 25 [2, 5, 79, 28657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime79 | exact ecPrime28657

private theorem ecPrime1413475754526732055667063 : Nat.Prime 1413475754526732055667063 := by
  refine partialOrder 1413475754526732055667063 919804648620368491545689 51866427523558 46 [2, 1145509, 22639031] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1145509 | exact ecPrime22639031

public theorem primeLeaf : Nat.Prime 1413475754526732055667063 := ecPrime1413475754526732055667063

end TailCertificate.DNew.P3628F0

public theorem TailCertificate.DNew.prime_1413475754526732055667063 : Nat.Prime 1413475754526732055667063 := TailCertificate.DNew.P3628F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1413475754526732055667063


namespace TailCertificate.DNew.P3628F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime701 : Nat.Prime 701 := by norm_num

private theorem ecPrime1559 : Nat.Prime 1559 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime877 : Nat.Prime 877 := by norm_num

private theorem ecPrime2883577 : Nat.Prime 2883577 := by
  refine fastPratt 2883577 5 22 [2, 2, 2, 3, 137, 877] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime137 | exact ecPrime877

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime98717 : Nat.Prime 98717 := by norm_num

private theorem ecPrime1382039 : Nat.Prime 1382039 := by
  refine fastPratt 1382039 7 21 [2, 7, 98717] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime98717

private theorem ecPrime4161170168789 : Nat.Prime 4161170168789 := by
  refine fastPratt 4161170168789 2 42 [2, 2, 19, 173, 229, 1382039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime173 | exact ecPrime229 | exact ecPrime1382039

private theorem ecPrime9321021178087361 : Nat.Prime 9321021178087361 := by
  refine fastPratt 9321021178087361 3 54 [2, 2, 2, 2, 2, 2, 5, 7, 4161170168789] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime4161170168789

private theorem ecPrime12519967292093321504040224243087903545741203801933072966269147151373511327399315746181 : Nat.Prime 12519967292093321504040224243087903545741203801933072966269147151373511327399315746181 := by
  refine blsCheck 12519967292093321504040224243087903545741203801933072966269147151373511327399315746181 7380451687605357606586447263780839054719123173361454897250526102552541598220249201206 109857770982463358508617558120020 51983163447258001581832892822429 1037388975695408236544 51983163447258001581832892822428 107 [2, 2, 5, 11, 17, 701, 1559, 2883577, 9321021178087361] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime17 | exact ecPrime701 | exact ecPrime1559 | exact ecPrime2883577 | exact ecPrime9321021178087361

public theorem primeLeaf : Nat.Prime 12519967292093321504040224243087903545741203801933072966269147151373511327399315746181 := ecPrime12519967292093321504040224243087903545741203801933072966269147151373511327399315746181

end TailCertificate.DNew.P3628F1

public theorem TailCertificate.DNew.prime_12519967292093321504040224243087903545741203801933072966269147151373511327399315746181 : Nat.Prime 12519967292093321504040224243087903545741203801933072966269147151373511327399315746181 := TailCertificate.DNew.P3628F1.primeLeaf

#print axioms TailCertificate.DNew.prime_12519967292093321504040224243087903545741203801933072966269147151373511327399315746181

