import Erdos307.TailAudit.Family
import Erdos307.TailAudit.GridRegistry

namespace TailCertificate
open Erdos307

/-- No choice of the new prime, and no assignment of the union to the two sets,
solves the original reciprocal-sum equation for this certified base. -/
theorem GridRow.no_solution (r : GridRow) {q : Nat} (hq : q.Prime) (hf : q ∉ r.terms.toFinset)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.terms.toFinset ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 := by
  obtain ⟨hnd,hprod,hmass,hAB⟩ := r.linked
  have hS : ∀ p ∈ r.terms.toFinset, p.Prime := by
    intro p h
    have hmem : p ∈ P ∪ Q := hu ▸ Finset.mem_union_left _ h
    exact (Finset.mem_union.mp hmem).elim (hp p) (ht p)
  have hd : dprod r.terms.toFinset = r.d := by
    change (r.terms.toFinset.prod fun p => p) = _
    rw [List.prod_toFinset _ hnd]
    simpa using hprod
  have ha : csum r.terms.toFinset + 2*dprod r.terms.toFinset = r.plus := by
    unfold csum
    rw [hd, List.sum_toFinset _ hnd]
    exact hmass
  exact excludes_family hS hd ha hAB r.excluded hq hf hp ht hu

end TailCertificate
