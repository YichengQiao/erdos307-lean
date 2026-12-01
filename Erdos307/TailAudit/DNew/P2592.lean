module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2592F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime14653 : Nat.Prime 14653 := by norm_num

public theorem primeLeaf : Nat.Prime 14653 := ecPrime14653

end TailCertificate.DNew.P2592F0

public theorem TailCertificate.DNew.prime_14653 : Nat.Prime 14653 := TailCertificate.DNew.P2592F0.primeLeaf

#print axioms TailCertificate.DNew.prime_14653


namespace TailCertificate.DNew.P2592F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime857 : Nat.Prime 857 := by norm_num

private theorem ecPrime5417 : Nat.Prime 5417 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime16369 : Nat.Prime 16369 := by norm_num

private theorem ecPrime5107129 : Nat.Prime 5107129 := by
  refine fastPratt 5107129 7 23 [2, 2, 2, 3, 13, 16369] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime16369

private theorem ecPrime13633712481744900535315532064262753 : Nat.Prime 13633712481744900535315532064262753 := by
  refine partialOrder 13633712481744900535315532064262753 13609209799074868835590044155489769 371001207150908448 59 [2, 2, 2, 2, 2, 3, 163, 857, 5417, 5107129] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime163 | exact ecPrime857 | exact ecPrime5417 | exact ecPrime5107129

public theorem primeLeaf : Nat.Prime 13633712481744900535315532064262753 := ecPrime13633712481744900535315532064262753

end TailCertificate.DNew.P2592F1

public theorem TailCertificate.DNew.prime_13633712481744900535315532064262753 : Nat.Prime 13633712481744900535315532064262753 := TailCertificate.DNew.P2592F1.primeLeaf

#print axioms TailCertificate.DNew.prime_13633712481744900535315532064262753


namespace TailCertificate.DNew.P2592F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37223 : Nat.Prime 37223 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime3637 : Nat.Prime 3637 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime1249403 : Nat.Prime 1249403 := by
  refine fastPratt 1249403 2 21 [2, 7, 7, 11, 19, 61] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime19 | exact ecPrime61

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime168899 : Nat.Prime 168899 := by norm_num

private theorem ecPrime169236799 : Nat.Prime 169236799 := by
  refine fastPratt 169236799 6 28 [2, 3, 167, 168899] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime167 | exact ecPrime168899

private theorem ecPrime676947197 : Nat.Prime 676947197 := by
  refine fastPratt 676947197 2 30 [2, 2, 169236799] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime169236799

private theorem ecPrime121850495461 : Nat.Prime 121850495461 := by
  refine fastPratt 121850495461 2 37 [2, 2, 3, 3, 5, 676947197] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime676947197

private theorem ecPrime109357177705565096452938146232799562617463414346584744648707809601 : Nat.Prime 109357177705565096452938146232799562617463414346584744648707809601 := by
  refine blsCheck 109357177705565096452938146232799562617463414346584744648707809601 53226984700830785161993288659494853548814578828136105895971375225 95176741232470916717473348800 3612920874047997606534364967 12072178 3612920874047997606534364966 97 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 23, 173, 3637, 1249403, 121850495461] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime173 | exact ecPrime3637 | exact ecPrime1249403 | exact ecPrime121850495461

private theorem ecPrime5983785271829346890343543427318542235385465788167698206586510671263693811 : Nat.Prime 5983785271829346890343543427318542235385465788167698206586510671263693811 := by
  refine fastPratt 5983785271829346890343543427318542235385465788167698206586510671263693811 11 242 [2, 3, 5, 7, 7, 37223, 109357177705565096452938146232799562617463414346584744648707809601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime37223 | exact ecPrime109357177705565096452938146232799562617463414346584744648707809601

public theorem primeLeaf : Nat.Prime 5983785271829346890343543427318542235385465788167698206586510671263693811 := ecPrime5983785271829346890343543427318542235385465788167698206586510671263693811

end TailCertificate.DNew.P2592F2

public theorem TailCertificate.DNew.prime_5983785271829346890343543427318542235385465788167698206586510671263693811 : Nat.Prime 5983785271829346890343543427318542235385465788167698206586510671263693811 := TailCertificate.DNew.P2592F2.primeLeaf

#print axioms TailCertificate.DNew.prime_5983785271829346890343543427318542235385465788167698206586510671263693811

