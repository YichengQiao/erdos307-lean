import Erdos307.TailAudit.GPU12Families
import Erdos307.FactorAudit.GPU13Row3504

namespace TailCertificate.Early3504Families
open Erdos307

def pools (g : List ECFamilies.Group) := NewFactor.GPU13Row3504.r.pool :: GPU12Families.pools g

theorem pinned {g : List ECFamilies.Group} {v : List Nat} (h : v∈pools g) :
    v∈survivorPools := by
  rcases List.mem_cons.mp h with rfl|hc
  · exact NewFactor.GPU13Row3504.member
  · exact GPU12Families.pinned hc

theorem no_solution {g : List ECFamilies.Group} {v : List Nat} (hv : v∈pools g)
    {q : Nat} (hq : q.Prime) (hf : q∉(forced39++v).toFinset) {P Q : Finset Nat}
    (hp : ∀ p∈P,p.Prime) (hr : ∀ p∈Q,p.Prime) (hu : P∪Q=(forced39++v).toFinset∪{q}) :
    (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)≠1 := by
  rcases List.mem_cons.mp hv with rfl|hc
  · exact NewFactor.GPU13Row3504.excludes hq hf hp hr hu
  · exact GPU12Families.no_solution hc hq hf hp hr hu

#print axioms pinned
#print axioms no_solution
end TailCertificate.Early3504Families
