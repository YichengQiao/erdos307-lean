module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2661F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime62983 : Nat.Prime 62983 := by norm_num

public theorem primeLeaf : Nat.Prime 62983 := ecPrime62983

end TailCertificate.DNew.P2661F0

public theorem TailCertificate.DNew.prime_62983 : Nat.Prime 62983 := TailCertificate.DNew.P2661F0.primeLeaf

#print axioms TailCertificate.DNew.prime_62983


namespace TailCertificate.DNew.P2661F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime587 : Nat.Prime 587 := by norm_num

private theorem ecPrime2017 : Nat.Prime 2017 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19543 : Nat.Prime 19543 := by norm_num

private theorem ecPrime8208061 : Nat.Prime 8208061 := by
  refine fastPratt 8208061 2 23 [2, 2, 3, 5, 7, 19543] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime19543

private theorem ecPrime45029500599685876266691354559472760224847127 : Nat.Prime 45029500599685876266691354559472760224847127 := by
  refine blsCheck 45029500599685876266691354559472760224847127 535417509158069043756486374540655131184208 37764815827438034 24317788753678329 31573475365 24317788753678328 56 [2, 29, 67, 587, 2017, 8208061] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime67 | exact ecPrime587 | exact ecPrime2017 | exact ecPrime8208061

public theorem primeLeaf : Nat.Prime 45029500599685876266691354559472760224847127 := ecPrime45029500599685876266691354559472760224847127

end TailCertificate.DNew.P2661F1

public theorem TailCertificate.DNew.prime_45029500599685876266691354559472760224847127 : Nat.Prime 45029500599685876266691354559472760224847127 := TailCertificate.DNew.P2661F1.primeLeaf

#print axioms TailCertificate.DNew.prime_45029500599685876266691354559472760224847127


namespace TailCertificate.DNew.P2661F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime374483 : Nat.Prime 374483 := by norm_num

private theorem ecPrime47184859 : Nat.Prime 47184859 := by
  refine fastPratt 47184859 2 26 [2, 3, 3, 7, 374483] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime374483

private theorem ecPrime857273 : Nat.Prime 857273 := by norm_num

private theorem ecPrime1714547 : Nat.Prime 1714547 := by
  refine fastPratt 1714547 2 21 [2, 857273] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime857273

private theorem ecPrime82298257 : Nat.Prime 82298257 := by
  refine fastPratt 82298257 7 27 [2, 2, 2, 2, 3, 1714547] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1714547

private theorem ecPrime4243 : Nat.Prime 4243 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime15913 : Nat.Prime 15913 := by norm_num

private theorem ecPrime69317029 : Nat.Prime 69317029 := by
  refine fastPratt 69317029 2 27 [2, 2, 3, 3, 11, 11, 15913] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime15913

private theorem ecPrime4705794464753 : Nat.Prime 4705794464753 := by
  refine fastPratt 4705794464753 3 43 [2, 2, 2, 2, 4243, 69317029] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4243 | exact ecPrime69317029

private theorem ecPrime65881122506543 : Nat.Prime 65881122506543 := by
  refine fastPratt 65881122506543 7 46 [2, 7, 4705794464753] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime4705794464753

private theorem ecPrime3245248235026836415533833638749086689573050426070417465951451 : Nat.Prime 3245248235026836415533833638749086689573050426070417465951451 := by
  refine partialOrder 3245248235026836415533833638749086689573050426070417465951451 794959720142978917576184995351285214777096637663432821484497 243040077208077903422528834193550 108 [2, 5, 5, 19, 47184859, 82298257, 65881122506543] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime47184859 | exact ecPrime82298257 | exact ecPrime65881122506543

public theorem primeLeaf : Nat.Prime 3245248235026836415533833638749086689573050426070417465951451 := ecPrime3245248235026836415533833638749086689573050426070417465951451

end TailCertificate.DNew.P2661F2

public theorem TailCertificate.DNew.prime_3245248235026836415533833638749086689573050426070417465951451 : Nat.Prime 3245248235026836415533833638749086689573050426070417465951451 := TailCertificate.DNew.P2661F2.primeLeaf

#print axioms TailCertificate.DNew.prime_3245248235026836415533833638749086689573050426070417465951451

