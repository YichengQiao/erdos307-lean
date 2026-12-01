import Erdos307.TailAudit.GPU09Families
import Erdos307.FactorGPU10.Families

namespace TailCertificate.GPU10Families
open Erdos307

def pools (g : List ECFamilies.Group) := GPU09Families.pools g ++ NewFactor.GPU10.rows.map NewFactor.Row.pool

theorem pinned {g : List ECFamilies.Group} {v : List Nat} (h : v ∈ pools g) :
    v ∈ survivorPools := by
  simp only [pools,List.mem_append,List.mem_map] at h
  rcases h with hv | ⟨r,hr,rfl⟩
  · exact GPU09Families.pinned hv
  · exact NewFactor.GPU10.survivors hr

theorem no_solution {g : List ECFamilies.Group} {v : List Nat} (hv : v ∈ pools g)
    {q : Nat} (hq : q.Prime) (hf : q ∉ (forced39++v).toFinset) {P Q : Finset Nat}
    (hP : ∀ p ∈ P,p.Prime) (hQ : ∀ p ∈ Q,p.Prime)
    (hu : P ∪ Q = (forced39++v).toFinset ∪ {q}) :
    (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ p ∈ Q,(p:ℚ)⁻¹) ≠ 1 := by
  simp only [pools,List.mem_append,List.mem_map] at hv
  rcases hv with h | ⟨r,hr,rfl⟩
  · exact GPU09Families.no_solution h hq hf hP hQ hu
  · exact NewFactor.GPU10.excludes hr hq hf hP hQ hu

#print axioms no_solution
end TailCertificate.GPU10Families

