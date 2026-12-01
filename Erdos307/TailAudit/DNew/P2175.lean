module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2175F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime601 : Nat.Prime 601 := by norm_num

private theorem ecPrime2681663 : Nat.Prime 2681663 := by
  refine fastPratt 2681663 5 22 [2, 23, 97, 601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime97 | exact ecPrime601

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime743 : Nat.Prime 743 := by norm_num

private theorem ecPrime477557 : Nat.Prime 477557 := by norm_num

private theorem ecPrime610661 : Nat.Prime 610661 := by norm_num

private theorem ecPrime131306685191925667 : Nat.Prime 131306685191925667 := by
  refine fastPratt 131306685191925667 2 57 [2, 3, 101, 743, 477557, 610661] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime101 | exact ecPrime743 | exact ecPrime477557 | exact ecPrime610661

private theorem ecPrime704240558663669919888443 : Nat.Prime 704240558663669919888443 := by
  refine fastPratt 704240558663669919888443 2 80 [2, 2681663, 131306685191925667] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2681663 | exact ecPrime131306685191925667

public theorem primeLeaf : Nat.Prime 704240558663669919888443 := ecPrime704240558663669919888443

end TailCertificate.DNew.P2175F0

public theorem TailCertificate.DNew.prime_704240558663669919888443 : Nat.Prime 704240558663669919888443 := TailCertificate.DNew.P2175F0.primeLeaf

#print axioms TailCertificate.DNew.prime_704240558663669919888443


namespace TailCertificate.DNew.P2175F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime593 : Nat.Prime 593 := by norm_num

private theorem ecPrime1283 : Nat.Prime 1283 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime54331 : Nat.Prime 54331 := by norm_num

private theorem ecPrime1521269 : Nat.Prime 1521269 := by
  refine fastPratt 1521269 2 21 [2, 2, 7, 54331] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime54331

private theorem ecPrime66935837 : Nat.Prime 66935837 := by
  refine fastPratt 66935837 2 26 [2, 2, 11, 1521269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime1521269

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime1213 : Nat.Prime 1213 := by norm_num

private theorem ecPrime2837 : Nat.Prime 2837 := by norm_num

private theorem ecPrime32251685533 : Nat.Prime 32251685533 := by
  refine fastPratt 32251685533 2 35 [2, 2, 3, 11, 71, 1213, 2837] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime71 | exact ecPrime1213 | exact ecPrime2837

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime373 : Nat.Prime 373 := by norm_num

private theorem ecPrime81559 : Nat.Prime 81559 := by norm_num

private theorem ecPrime449399 : Nat.Prime 449399 := by norm_num

private theorem ecPrime11976141866080669 : Nat.Prime 11976141866080669 := by
  refine fastPratt 11976141866080669 2 54 [2, 2, 3, 73, 373, 81559, 449399] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime73 | exact ecPrime373 | exact ecPrime81559 | exact ecPrime449399

private theorem ecPrime25993213616093674047039432925657708347618084899474030833245352605990308950187969452463 : Nat.Prime 25993213616093674047039432925657708347618084899474030833245352605990308950187969452463 := by
  refine blsCheck 25993213616093674047039432925657708347618084899474030833245352605990308950187969452463 1790710320126196363887355175866504472234319907133299346408265375256183169142141165270 1927682356112198966219217594977661773396638 1918084692725586632288745911407012844119621 6 1918084692725586632288745911407012844119620 141 [2, 7, 7, 593, 1283, 66935837, 32251685533, 11976141866080669] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime593 | exact ecPrime1283 | exact ecPrime66935837 | exact ecPrime32251685533 | exact ecPrime11976141866080669

public theorem primeLeaf : Nat.Prime 25993213616093674047039432925657708347618084899474030833245352605990308950187969452463 := ecPrime25993213616093674047039432925657708347618084899474030833245352605990308950187969452463

end TailCertificate.DNew.P2175F1

public theorem TailCertificate.DNew.prime_25993213616093674047039432925657708347618084899474030833245352605990308950187969452463 : Nat.Prime 25993213616093674047039432925657708347618084899474030833245352605990308950187969452463 := TailCertificate.DNew.P2175F1.primeLeaf

#print axioms TailCertificate.DNew.prime_25993213616093674047039432925657708347618084899474030833245352605990308950187969452463

