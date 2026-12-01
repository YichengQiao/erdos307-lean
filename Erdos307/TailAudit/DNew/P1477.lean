module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1477F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1319 : Nat.Prime 1319 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime1151 : Nat.Prime 1151 := by norm_num

private theorem ecPrime4973 : Nat.Prime 4973 := by norm_num

private theorem ecPrime3760960846381 : Nat.Prime 3760960846381 := by
  refine fastPratt 3760960846381 6 42 [2, 2, 3, 5, 47, 233, 1151, 4973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime47 | exact ecPrime233 | exact ecPrime1151 | exact ecPrime4973

private theorem ecPrime9921414712753079 : Nat.Prime 9921414712753079 := by
  refine fastPratt 9921414712753079 7 54 [2, 1319, 3760960846381] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1319 | exact ecPrime3760960846381

private theorem ecPrime317485270808098529 : Nat.Prime 317485270808098529 := by
  refine fastPratt 317485270808098529 3 59 [2, 2, 2, 2, 2, 9921414712753079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime9921414712753079

public theorem primeLeaf : Nat.Prime 317485270808098529 := ecPrime317485270808098529

end TailCertificate.DNew.P1477F0

public theorem TailCertificate.DNew.prime_317485270808098529 : Nat.Prime 317485270808098529 := TailCertificate.DNew.P1477F0.primeLeaf

#print axioms TailCertificate.DNew.prime_317485270808098529


namespace TailCertificate.DNew.P1477F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime942943 : Nat.Prime 942943 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime809 : Nat.Prime 809 := by norm_num

private theorem ecPrime115695091 : Nat.Prime 115695091 := by
  refine fastPratt 115695091 13 27 [2, 3, 3, 5, 7, 227, 809] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime227 | exact ecPrime809

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime416543 : Nat.Prime 416543 := by norm_num

private theorem ecPrime514847149 : Nat.Prime 514847149 := by
  refine fastPratt 514847149 2 29 [2, 2, 3, 103, 416543] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime103 | exact ecPrime416543

private theorem ecPrime12356331577 : Nat.Prime 12356331577 := by
  refine fastPratt 12356331577 5 34 [2, 2, 2, 3, 514847149] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime514847149

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime446053 : Nat.Prime 446053 := by norm_num

private theorem ecPrime5383680709329605534413 : Nat.Prime 5383680709329605534413 := by
  refine partialOrder 5383680709329605534413 1082879052535502400020 1270785370668 41 [2, 2, 3, 11, 113, 191, 446053] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime113 | exact ecPrime191 | exact ecPrime446053

private theorem ecPrime2173309055137728886423990192941239593295765917018052068750017972963120764094255437946628512312481 : Nat.Prime 2173309055137728886423990192941239593295765917018052068750017972963120764094255437946628512312481 := by
  refine partialOrder 2173309055137728886423990192941239593295765917018052068750017972963120764094255437946628512312481 1528728296753438828413067389917662343483734258081649505563277272219560190766158418100159380022824 3483457043338692883671822542404220439727681782240 162 [2, 2, 2, 2, 2, 3, 5, 942943, 115695091, 12356331577, 5383680709329605534413] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime942943 | exact ecPrime115695091 | exact ecPrime12356331577 | exact ecPrime5383680709329605534413

public theorem primeLeaf : Nat.Prime 2173309055137728886423990192941239593295765917018052068750017972963120764094255437946628512312481 := ecPrime2173309055137728886423990192941239593295765917018052068750017972963120764094255437946628512312481

end TailCertificate.DNew.P1477F1

public theorem TailCertificate.DNew.prime_2173309055137728886423990192941239593295765917018052068750017972963120764094255437946628512312481 : Nat.Prime 2173309055137728886423990192941239593295765917018052068750017972963120764094255437946628512312481 := TailCertificate.DNew.P1477F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2173309055137728886423990192941239593295765917018052068750017972963120764094255437946628512312481

