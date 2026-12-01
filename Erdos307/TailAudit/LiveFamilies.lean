import Erdos307.TailAudit.CombinedFamilies
import Erdos307.TailAudit.ECGroup
import Erdos307.FactorNext.Families
import Erdos307.FactorFurther.Families
import Erdos307.TailAudit.LiveOrder

namespace TailCertificate.LiveFamilies
open Erdos307

def pools (g : List ECFamilies.Group) :=
  CombinedFamilies.pools ++ NewFactor.Next.rows.map NewFactor.Row.pool ++
  NewFactor.Further.rows.map NewFactor.Row.pool ++ ECFamilies.pools g

theorem pinned {g : List ECFamilies.Group} {v : List Nat} (hv : v ∈ pools g) : v ∈ survivorPools := by
  simp only [pools,List.mem_append,List.mem_map] at hv
  rcases hv with ((hc | ⟨r,hr,rfl⟩) | ⟨r,hr,rfl⟩) | he
  · exact CombinedFamilies.pinned hc
  · exact NewFactor.Next.survivors hr
  · exact NewFactor.Further.survivors hr
  · exact ECFamilies.pinned he

theorem no_solution {g : List ECFamilies.Group} {v : List Nat} (hv : v ∈ pools g) {q : Nat}
    (hq : q.Prime) (hf : q ∉ (forced39++v).toFinset) {P Q : Finset Nat}
    (hP : ∀ p ∈ P,p.Prime) (hQ : ∀ p ∈ Q,p.Prime)
    (hu : P ∪ Q = (forced39++v).toFinset ∪ {q}) :
    (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ p ∈ Q,(p:ℚ)⁻¹) ≠ 1 := by
  simp only [pools,List.mem_append,List.mem_map] at hv
  rcases hv with ((hc | ⟨r,hr,rfl⟩) | ⟨r,hr,rfl⟩) | he
  · exact CombinedFamilies.no_solution hc hq hf hP hQ hu
  · exact NewFactor.Next.excludes hr hq hf hP hQ hu
  · exact NewFactor.Further.excludes hr hq hf hP hQ hu
  · exact ECFamilies.no_solution he hq hf hP hQ hu

/-- Sorting the packed representations supplies a fast sufficient check of base distinctness. -/
theorem unique_of_sorted (vs : List (List Nat))
    (h : (LiveOrder.order 12 (vs.map NewFactor.code)).IsChain (· < ·)) : vs.Nodup := by
  apply List.Nodup.of_map NewFactor.code
  exact (LiveOrder.order_perm 12 _).nodup_iff.mp (List.isChain_iff_pairwise.mp h).nodup

#print axioms no_solution
end TailCertificate.LiveFamilies
