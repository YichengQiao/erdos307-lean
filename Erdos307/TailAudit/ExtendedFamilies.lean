import Erdos307.TailAudit.FamilyList
import Erdos307.TailAudit.GridExtra.All

namespace TailCertificate.ExtendedFamilies
open Erdos307
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def newer := GridExtra.all.map FamilyList.gridPool
def pools := FamilyList.pools ++ newer
private def pin (r : GridRow) : NewFactor.Row := ⟨r.id,FamilyList.gridPool r,0,0,0,false,0⟩
theorem grid_pinned : GridExtra.all.all (fun r => NewFactor.pinnedAt (pin r)) = true := by decide
theorem grid_linked : GridExtra.all.all (fun r => r.terms == forced39 ++ FamilyList.gridPool r) = true := by decide
theorem count : pools.length = 1021 := by decide
theorem distinct : pools.Nodup := by
  apply List.Nodup.of_map NewFactor.code
  decide +kernel

theorem pinned {V : List Nat} (hm : V ∈ pools) : V ∈ survivorPools := by
  rcases List.mem_append.mp hm with h | h
  · exact FamilyList.pinned h
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact NewFactor.pinned_of_check (r := pin r) (List.all_eq_true.mp grid_pinned r hr)

theorem no_solution {V : List Nat} (hm : V ∈ pools) {q : Nat} (hq : q.Prime)
    (hf : q ∉ (forced39++V).toFinset) {P Q : Finset Nat} (hp : ∀ p ∈ P,p.Prime)
    (ht : ∀ p ∈ Q,p.Prime) (hu : P ∪ Q = (forced39++V).toFinset ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 := by
  rcases List.mem_append.mp hm with h | h
  · exact FamilyList.no_solution h hq hf hp ht hu
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have he := beq_iff_eq.mp (List.all_eq_true.mp grid_linked r hr)
    rw [← he] at hf hu
    exact r.no_solution hq hf hp ht hu

end TailCertificate.ExtendedFamilies
