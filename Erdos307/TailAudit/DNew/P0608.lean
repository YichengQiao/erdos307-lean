module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0608F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime14639 : Nat.Prime 14639 := by norm_num

private theorem ecPrime189018769 : Nat.Prime 189018769 := by
  refine fastPratt 189018769 29 28 [2, 2, 2, 2, 3, 269, 14639] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime269 | exact ecPrime14639

private theorem ecPrime756075077 : Nat.Prime 756075077 := by
  refine fastPratt 756075077 2 30 [2, 2, 189018769] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime189018769

public theorem primeLeaf : Nat.Prime 756075077 := ecPrime756075077

end TailCertificate.DNew.P0608F0

public theorem TailCertificate.DNew.prime_756075077 : Nat.Prime 756075077 := TailCertificate.DNew.P0608F0.primeLeaf

#print axioms TailCertificate.DNew.prime_756075077


namespace TailCertificate.DNew.P0608F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime701 : Nat.Prime 701 := by norm_num

private theorem ecPrime916457 : Nat.Prime 916457 := by norm_num

private theorem ecPrime2569745429 : Nat.Prime 2569745429 := by
  refine fastPratt 2569745429 2 32 [2, 2, 701, 916457] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime701 | exact ecPrime916457

public theorem primeLeaf : Nat.Prime 2569745429 := ecPrime2569745429

end TailCertificate.DNew.P0608F1

public theorem TailCertificate.DNew.prime_2569745429 : Nat.Prime 2569745429 := TailCertificate.DNew.P0608F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2569745429


namespace TailCertificate.DNew.P0608F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1789 : Nat.Prime 1789 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime15817 : Nat.Prime 15817 := by norm_num

private theorem ecPrime5662487 : Nat.Prime 5662487 := by
  refine fastPratt 5662487 5 23 [2, 179, 15817] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime179 | exact ecPrime15817

private theorem ecPrime20260378487 : Nat.Prime 20260378487 := by
  refine fastPratt 20260378487 5 35 [2, 1789, 5662487] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1789 | exact ecPrime5662487

public theorem primeLeaf : Nat.Prime 20260378487 := ecPrime20260378487

end TailCertificate.DNew.P0608F2

public theorem TailCertificate.DNew.prime_20260378487 : Nat.Prime 20260378487 := TailCertificate.DNew.P0608F2.primeLeaf

#print axioms TailCertificate.DNew.prime_20260378487


namespace TailCertificate.DNew.P0608F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2099 : Nat.Prime 2099 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime2131 : Nat.Prime 2131 := by norm_num

private theorem ecPrime7307 : Nat.Prime 7307 := by norm_num

private theorem ecPrime137898697753 : Nat.Prime 137898697753 := by
  refine fastPratt 137898697753 5 38 [2, 2, 2, 3, 3, 3, 41, 2131, 7307] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime2131 | exact ecPrime7307

private theorem ecPrime4052291132169659 : Nat.Prime 4052291132169659 := by
  refine fastPratt 4052291132169659 2 52 [2, 7, 2099, 137898697753] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime2099 | exact ecPrime137898697753

public theorem primeLeaf : Nat.Prime 4052291132169659 := ecPrime4052291132169659

end TailCertificate.DNew.P0608F3

public theorem TailCertificate.DNew.prime_4052291132169659 : Nat.Prime 4052291132169659 := TailCertificate.DNew.P0608F3.primeLeaf

#print axioms TailCertificate.DNew.prime_4052291132169659


namespace TailCertificate.DNew.P0608F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime2711 : Nat.Prime 2711 := by norm_num

private theorem ecPrime4133 : Nat.Prime 4133 := by norm_num

private theorem ecPrime167677 : Nat.Prime 167677 := by norm_num

private theorem ecPrime1676771 : Nat.Prime 1676771 := by
  refine fastPratt 1676771 2 21 [2, 5, 167677] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime167677

private theorem ecPrime10060627 : Nat.Prime 10060627 := by
  refine fastPratt 10060627 2 24 [2, 3, 1676771] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1676771

private theorem ecPrime40242509 : Nat.Prime 40242509 := by
  refine fastPratt 40242509 2 26 [2, 2, 10060627] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime10060627

private theorem ecPrime743984550158135551 : Nat.Prime 743984550158135551 := by
  refine fastPratt 743984550158135551 3 60 [2, 3, 5, 5, 11, 2711, 4133, 40242509] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime2711 | exact ecPrime4133 | exact ecPrime40242509

public theorem primeLeaf : Nat.Prime 743984550158135551 := ecPrime743984550158135551

end TailCertificate.DNew.P0608F4

public theorem TailCertificate.DNew.prime_743984550158135551 : Nat.Prime 743984550158135551 := TailCertificate.DNew.P0608F4.primeLeaf

#print axioms TailCertificate.DNew.prime_743984550158135551


namespace TailCertificate.DNew.P0608F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1069 : Nat.Prime 1069 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime33679 : Nat.Prime 33679 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime76651 : Nat.Prime 76651 := by norm_num

private theorem ecPrime760531223 : Nat.Prime 760531223 := by
  refine fastPratt 760531223 5 30 [2, 11, 11, 41, 76651] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime41 | exact ecPrime76651

private theorem ecPrime1521062447 : Nat.Prime 1521062447 := by
  refine fastPratt 1521062447 5 31 [2, 760531223] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime760531223

private theorem ecPrime307367172915079 : Nat.Prime 307367172915079 := by
  refine fastPratt 307367172915079 15 49 [2, 3, 33679, 1521062447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime33679 | exact ecPrime1521062447

private theorem ecPrime609400334133575400357441058644295499883438713021 : Nat.Prime 609400334133575400357441058644295499883438713021 := by
  refine blsCheck 609400334133575400357441058644295499883438713021 307335895280732011406844079489794107547230141777 6571510156924389020 493359187721841461 14111472087 493359187721841460 63 [2, 2, 5, 1069, 307367172915079] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1069 | exact ecPrime307367172915079

public theorem primeLeaf : Nat.Prime 609400334133575400357441058644295499883438713021 := ecPrime609400334133575400357441058644295499883438713021

end TailCertificate.DNew.P0608F5

public theorem TailCertificate.DNew.prime_609400334133575400357441058644295499883438713021 : Nat.Prime 609400334133575400357441058644295499883438713021 := TailCertificate.DNew.P0608F5.primeLeaf

#print axioms TailCertificate.DNew.prime_609400334133575400357441058644295499883438713021

