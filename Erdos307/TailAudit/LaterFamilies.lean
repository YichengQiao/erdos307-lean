import Erdos307.TailAudit.LiveFamilies
import Erdos307.FactorSIQS.Families
import Erdos307.FactorAudit.RowSevenCado

namespace TailCertificate.LaterFamilies
open Erdos307

def pools (g : List ECFamilies.Group) := LiveFamilies.pools g ++
  NewFactor.SIQS.rows.map NewFactor.Row.pool ++ [NewFactor.RowSevenCado.r.pool]

theorem pinned {g : List ECFamilies.Group} {v : List Nat} (hv : v ∈ pools g) : v ∈ survivorPools := by
  simp only [pools,List.mem_append,List.mem_map,List.mem_singleton] at hv
  rcases hv with (h | ⟨r,hr,rfl⟩) | rfl
  · exact LiveFamilies.pinned h
  · exact NewFactor.SIQS.survivors hr
  · exact NewFactor.RowSevenCado.member

theorem no_solution {g : List ECFamilies.Group} {v : List Nat} (hv : v ∈ pools g) {q : Nat}
    (hq : q.Prime) (hf : q ∉ (forced39++v).toFinset) {P Q : Finset Nat}
    (hP : ∀ p ∈ P,p.Prime) (hQ : ∀ p ∈ Q,p.Prime)
    (hu : P ∪ Q = (forced39++v).toFinset ∪ {q}) :
    (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ p ∈ Q,(p:ℚ)⁻¹) ≠ 1 := by
  simp only [pools,List.mem_append,List.mem_map,List.mem_singleton] at hv
  rcases hv with (h | ⟨r,hr,rfl⟩) | rfl
  · exact LiveFamilies.no_solution h hq hf hP hQ hu
  · exact NewFactor.SIQS.excludes hr hq hf hP hQ hu
  · exact NewFactor.RowSevenCado.excludes hq hf hP hQ hu

#print axioms no_solution
end TailCertificate.LaterFamilies
