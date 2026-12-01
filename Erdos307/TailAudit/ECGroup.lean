import Erdos307.TailAudit.GridFamily
import Erdos307.FactorAudit.Pinned

namespace TailCertificate.ECFamilies
open Erdos307

def pool (r : GridRow) := r.terms.drop 39
private def marker (r : GridRow) : NewFactor.Row := ⟨r.id,pool r,0,0,0,false,0⟩
def checked (r : GridRow) := NewFactor.pinnedAt (marker r) && (r.terms == forced39++pool r)

structure Group where
  rows : List GridRow
  verified : rows.all checked = true

def pools (groups : List Group) := groups.flatMap fun g => g.rows.map pool

private theorem of_mem {groups : List Group} {v : List Nat} (hv : v ∈ pools groups) :
    ∃ r : GridRow,pool r = v ∧ checked r = true := by
  obtain ⟨g,_,hr⟩ := List.mem_flatMap.mp hv
  obtain ⟨r,hm,he⟩ := List.mem_map.mp hr
  exact ⟨r,he,List.all_eq_true.mp g.verified r hm⟩

theorem pinned {groups : List Group} {v : List Nat} (hv : v ∈ pools groups) : v ∈ survivorPools := by
  obtain ⟨r,rfl,hc⟩ := of_mem hv
  exact NewFactor.pinned_of_check (r := marker r) (Bool.and_eq_true_iff.mp hc).1

theorem no_solution {groups : List Group} {v : List Nat} (hv : v ∈ pools groups) {q : Nat}
    (hq : q.Prime) (hf : q ∉ (forced39++v).toFinset) {P Q : Finset Nat}
    (hP : ∀ p ∈ P,p.Prime) (hQ : ∀ p ∈ Q,p.Prime)
    (hu : P ∪ Q = (forced39++v).toFinset ∪ {q}) :
    (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ p ∈ Q,(p:ℚ)⁻¹) ≠ 1 := by
  obtain ⟨r,rfl,hc⟩ := of_mem hv
  have he : r.terms = forced39++pool r := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2
  rw [← he] at hu hf
  exact r.no_solution hq hf hP hQ hu
end TailCertificate.ECFamilies
