import Erdos307.TailAudit.Early3504Families
import Erdos307.FactorAudit.GPU13Row2905

namespace TailCertificate.EarlyJacobiFamilies
open Erdos307

def pools (g : List ECFamilies.Group) := NewFactor.GPU13Row2905.r.pool :: Early3504Families.pools g

theorem pinned {g : List ECFamilies.Group} {v : List Nat} (h : v∈pools g) :
    v∈survivorPools := by
  rcases List.mem_cons.mp h with rfl|hc
  · exact NewFactor.GPU13Row2905.member
  · exact Early3504Families.pinned hc

theorem no_solution {g : List ECFamilies.Group} {v : List Nat} (hv : v∈pools g)
    {q : Nat} (hq : q.Prime) (hf : q∉(forced39++v).toFinset) {P Q : Finset Nat}
    (hp : ∀ p∈P,p.Prime) (hr : ∀ p∈Q,p.Prime) (hu : P∪Q=(forced39++v).toFinset∪{q}) :
    (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)≠1 := by
  rcases List.mem_cons.mp hv with rfl|hc
  · exact NewFactor.GPU13Row2905.excludes hq hf hp hr hu
  · exact Early3504Families.no_solution hc hq hf hp hr hu

#print axioms pinned
#print axioms no_solution
end TailCertificate.EarlyJacobiFamilies
