import Erdos307.FactorAudit.Families
import Erdos307.FactorAudit.Membership
import Erdos307.TailAudit.GridRows.All
import Erdos307.TailAudit.Row261.Result

namespace TailCertificate.FamilyList
open Erdos307
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def jacobiPools := NewFactor.rows.map NewFactor.Row.pool
def gridPool (r : GridRow) := r.terms.drop 39
def gridPools := GridRows.all.map gridPool
def pools := jacobiPools ++ gridPools ++ [Row261.pool]

private def pin (r : GridRow) : NewFactor.Row := ⟨r.id,gridPool r,0,0,0,false,0⟩

theorem grid_pinned : GridRows.all.all (fun r => NewFactor.pinnedAt (pin r)) = true := by decide
theorem grid_linked : GridRows.all.all (fun r => r.terms == forced39 ++ gridPool r) = true := by decide
theorem count : pools.length = 813 := by decide
theorem distinct : pools.Nodup := by
  apply List.Nodup.of_map NewFactor.code
  decide +kernel

theorem pinned {V : List Nat} (hm : V ∈ pools) : V ∈ survivorPools := by
  simp only [pools,jacobiPools,gridPools,List.mem_append,List.mem_map,List.mem_singleton] at hm
  rcases hm with ((⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩) | rfl)
  · exact NewFactor.survivors hr
  · exact NewFactor.pinned_of_check (r := pin r) (List.all_eq_true.mp grid_pinned r hr)
  · exact List.mem_of_getElem? Row261.pinned

/-- Every finite-set solution fails on every marked pool, for any fresh prime. -/
theorem no_solution {V : List Nat} (hm : V ∈ pools) {q : Nat} (hq : q.Prime)
    (hf : q ∉ (forced39++V).toFinset) {P Q : Finset Nat} (hp : ∀ p ∈ P,p.Prime)
    (ht : ∀ p ∈ Q,p.Prime) (hu : P ∪ Q = (forced39++V).toFinset ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 := by
  simp only [pools,jacobiPools,gridPools,List.mem_append,List.mem_map,List.mem_singleton] at hm
  rcases hm with ((⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩) | rfl)
  · exact NewFactor.excludes hr hq hf hp ht hu
  · have he := beq_iff_eq.mp (List.all_eq_true.mp grid_linked r hr)
    rw [← he] at hf hu
    exact r.no_solution hq hf hp ht hu
  · exact Row261.no_solution hq hf hp ht hu

end TailCertificate.FamilyList
