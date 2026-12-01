import Erdos307.KillAudit.Assembly
import Erdos307.KillAudit.All

namespace CertifiedKill
open Erdos307

/-- A family registry may grow without repeating the classification of all
single-tail bases. The two explicit residual hypotheses have no prime cutoff. -/
theorem sixtyone_of_registry (known : List (List Nat))
    (cert : ∀ v ∈ known,excludesFamily v) (pairs : PairSectorEmpty)
    (residual : ∀ v ∈ survivorPools.toFinset \ known.toFinset,excludesFamily v)
    {P Q : Finset Nat} (hp : ∀ p ∈ P,p.Prime) (hq : ∀ q ∈ Q,q.Prime)
    (he : (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ q ∈ Q,(q:ℚ)⁻¹) = 1) : 61 ≤ (P∪Q).card := by
  apply sixtyone_of_families pairs verified _ hp hq he
  intro v hv
  by_cases h : v ∈ known
  · exact cert v h
  · exact residual v (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv,fun hh => h (List.mem_toFinset.mp hh)⟩)

#print axioms verified
#print axioms sixtyone_of_registry
end CertifiedKill
