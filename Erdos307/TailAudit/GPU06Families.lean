import Erdos307.TailAudit.GPU05Families
import Erdos307.FactorGPU06.Families

namespace TailCertificate.GPU06Families
open Erdos307

def pools (g : List ECFamilies.Group) := GPU05Families.pools g ++ NewFactor.GPU06.rows.map NewFactor.Row.pool

theorem pinned {g : List ECFamilies.Group} {v : List Nat} (h : v ∈ pools g) :
    v ∈ survivorPools := by
  simp only [pools,List.mem_append,List.mem_map] at h
  rcases h with hv | ⟨r,hr,rfl⟩
  · exact GPU05Families.pinned hv
  · exact NewFactor.GPU06.survivors hr

theorem no_solution {g : List ECFamilies.Group} {v : List Nat} (hv : v ∈ pools g)
    {q : Nat} (hq : q.Prime) (hf : q ∉ (forced39++v).toFinset) {P Q : Finset Nat}
    (hP : ∀ p ∈ P,p.Prime) (hQ : ∀ p ∈ Q,p.Prime)
    (hu : P ∪ Q = (forced39++v).toFinset ∪ {q}) :
    (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ p ∈ Q,(p:ℚ)⁻¹) ≠ 1 := by
  simp only [pools,List.mem_append,List.mem_map] at hv
  rcases hv with h | ⟨r,hr,rfl⟩
  · exact GPU05Families.no_solution h hq hf hP hQ hu
  · exact NewFactor.GPU06.excludes hr hq hf hP hQ hu

#print axioms no_solution
end TailCertificate.GPU06Families

