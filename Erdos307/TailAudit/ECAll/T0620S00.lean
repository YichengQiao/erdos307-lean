module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0620
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime829 : Nat.Prime 829 := by norm_num

private theorem ecPrime401917 : Nat.Prime 401917 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime601 : Nat.Prime 601 := by norm_num

private theorem ecPrime20567423 : Nat.Prime 20567423 := by
  refine fastPratt 20567423 5 25 [2, 71, 241, 601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime71 | exact ecPrime241 | exact ecPrime601

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime264997 : Nat.Prime 264997 := by norm_num

private theorem ecPrime95398921 : Nat.Prime 95398921 := by
  refine fastPratt 95398921 11 27 [2, 2, 2, 3, 3, 5, 264997] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime264997

private theorem ecPrime503 : Nat.Prime 503 := by norm_num

private theorem ecPrime661 : Nat.Prime 661 := by norm_num

private theorem ecPrime109719391 : Nat.Prime 109719391 := by
  refine fastPratt 109719391 17 27 [2, 3, 5, 11, 503, 661] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime503 | exact ecPrime661

private theorem ecPrime125928874472933922387164564718622712405994809997845803280139288480014880727419344392008606693986291359 : Nat.Prime 125928874472933922387164564718622712405994809997845803280139288480014880727419344392008606693986291359 := by
  refine blsCheck 125928874472933922387164564718622712405994809997845803280139288480014880727419344392008606693986291359 42196774668117672655483371203757015919026908851812849456085267902620070999208452878625373784036290490 268156186155554347707329756929054444902 113044529007873440532726495949830357001 1751256181450069622894514 113044529007873440532726495949830357000 128 [2, 3, 3, 11, 79, 239, 829, 401917, 20567423, 95398921, 109719391] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime79 | exact ecPrime239 | exact ecPrime829 | exact ecPrime401917 | exact ecPrime20567423 | exact ecPrime95398921 | exact ecPrime109719391

private theorem ecPrime503715497891735689548658258874490849623979239991383213120557153920059522909677377568034426775945165437 : Nat.Prime 503715497891735689548658258874490849623979239991383213120557153920059522909677377568034426775945165437 := by
  refine fastPratt 503715497891735689548658258874490849623979239991383213120557153920059522909677377568034426775945165437 2 338 [2, 2, 125928874472933922387164564718622712405994809997845803280139288480014880727419344392008606693986291359] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime125928874472933922387164564718622712405994809997845803280139288480014880727419344392008606693986291359

public theorem hybridPrime503715497891735689548658258874490849623979239991383213120557153920059522909677377568034426775945165437 : Nat.Prime 503715497891735689548658258874490849623979239991383213120557153920059522909677377568034426775945165437 := ecPrime503715497891735689548658258874490849623979239991383213120557153920059522909677377568034426775945165437

end TailCertificate.ECAll.T0620
