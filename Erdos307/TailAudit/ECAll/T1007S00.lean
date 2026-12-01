module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T1007
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime30431 : Nat.Prime 30431 := by norm_num

private theorem ecPrime19354117 : Nat.Prime 19354117 := by
  refine fastPratt 19354117 2 25 [2, 2, 3, 53, 30431] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime53 | exact ecPrime30431

private theorem ecPrime547 : Nat.Prime 547 := by norm_num

private theorem ecPrime617 : Nat.Prime 617 := by norm_num

private theorem ecPrime4391 : Nat.Prime 4391 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime87683 : Nat.Prime 87683 := by norm_num

private theorem ecPrime2630491 : Nat.Prime 2630491 := by
  refine fastPratt 2630491 2 22 [2, 3, 5, 87683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime87683

private theorem ecPrime23100971963 : Nat.Prime 23100971963 := by
  refine fastPratt 23100971963 2 35 [2, 4391, 2630491] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4391 | exact ecPrime2630491

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime52963 : Nat.Prime 52963 := by norm_num

private theorem ecPrime132173 : Nat.Prime 132173 := by norm_num

private theorem ecPrime2741 : Nat.Prime 2741 := by norm_num

private theorem ecPrime1403393 : Nat.Prime 1403393 := by
  refine fastPratt 1403393 3 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2741

private theorem ecPrime2806787 : Nat.Prime 2806787 := by
  refine fastPratt 2806787 2 22 [2, 1403393] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1403393

private theorem ecPrime713563 : Nat.Prime 713563 := by norm_num

private theorem ecPrime2854253 : Nat.Prime 2854253 := by
  refine fastPratt 2854253 2 22 [2, 2, 713563] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime713563

private theorem ecPrime161491587601259725068522787472187807854041944526365098447 : Nat.Prime 161491587601259725068522787472187807854041944526365098447 := by
  refine blsCheck 161491587601259725068522787472187807854041944526365098447 30853203134862580396003369848505410742993429910046835991 4822982635877293875016054 4175510420180157482078535 6942541 4175510420180157482078534 82 [2, 43, 52963, 132173, 2806787, 2854253] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime52963 | exact ecPrime132173 | exact ecPrime2806787 | exact ecPrime2854253

private theorem ecPrime2518156069044740175176432809808257836030608542484140522007063191222492079 : Nat.Prime 2518156069044740175176432809808257836030608542484140522007063191222492079 := by
  refine fastPratt 2518156069044740175176432809808257836030608542484140522007063191222492079 11 241 [2, 547, 617, 23100971963, 161491587601259725068522787472187807854041944526365098447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime547 | exact ecPrime617 | exact ecPrime23100971963 | exact ecPrime161491587601259725068522787472187807854041944526365098447

private theorem ecPrime14426059406627385957149692168125659838512151140481507786980269645476791479647615929 : Nat.Prime 14426059406627385957149692168125659838512151140481507786980269645476791479647615929 := by
  refine fastPratt 14426059406627385957149692168125659838512151140481507786980269645476791479647615929 3 273 [2, 2, 2, 37, 19354117, 2518156069044740175176432809808257836030608542484140522007063191222492079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime19354117 | exact ecPrime2518156069044740175176432809808257836030608542484140522007063191222492079

public theorem hybridPrime14426059406627385957149692168125659838512151140481507786980269645476791479647615929 : Nat.Prime 14426059406627385957149692168125659838512151140481507786980269645476791479647615929 := ecPrime14426059406627385957149692168125659838512151140481507786980269645476791479647615929

end TailCertificate.ECAll.T1007
