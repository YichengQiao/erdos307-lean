import Erdos307.TailAudit.LaterFamilies
import Erdos307.FactorShort80.Families
import Erdos307.FactorGPU02.Families

namespace TailCertificate.GPU02Families
open Erdos307

def shortRows := NewFactor.Short80.rows.filter (fun r => r.id != 7)
def pools (g : List ECFamilies.Group) := LaterFamilies.pools g ++
  shortRows.map NewFactor.Row.pool ++ NewFactor.GPU02.rows.map NewFactor.Row.pool

theorem pinned {g : List ECFamilies.Group} {v : List Nat} (h : v ∈ pools g) :
    v ∈ survivorPools := by
  simp only [pools,List.mem_append,List.mem_map] at h
  rcases h with (hv | ⟨r,hr,rfl⟩) | ⟨r,hr,rfl⟩
  · exact LaterFamilies.pinned hv
  · exact NewFactor.Short80.survivors (List.mem_filter.mp hr).1
  · exact NewFactor.GPU02.survivors hr

theorem no_solution {g : List ECFamilies.Group} {v : List Nat} (hv : v ∈ pools g)
    {q : Nat} (hq : q.Prime) (hf : q ∉ (forced39++v).toFinset) {P Q : Finset Nat}
    (hP : ∀ p ∈ P,p.Prime) (hQ : ∀ p ∈ Q,p.Prime)
    (hu : P ∪ Q = (forced39++v).toFinset ∪ {q}) :
    (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ p ∈ Q,(p:ℚ)⁻¹) ≠ 1 := by
  simp only [pools,List.mem_append,List.mem_map] at hv
  rcases hv with (h | ⟨r,hr,rfl⟩) | ⟨r,hr,rfl⟩
  · exact LaterFamilies.no_solution h hq hf hP hQ hu
  · exact NewFactor.Short80.excludes (List.mem_filter.mp hr).1 hq hf hP hQ hu
  · exact NewFactor.GPU02.excludes hr hq hf hP hQ hu

#print axioms no_solution
end TailCertificate.GPU02Families

