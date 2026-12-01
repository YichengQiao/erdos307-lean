import Erdos307.PairAudit.Localization
import Erdos307.TailAudit.DNewSets.First418
import Erdos307.KillAudit.SurvivorReduction
import Erdos307.TailAudit.RegistryCounts
import Erdos307.TailAudit.GPU12Families
import Erdos307.TailAudit.ECSets.all1293

namespace TailCertificate.GPU12Families.First3593
open Erdos307
set_option maxRecDepth 131072
set_option maxHeartbeats 0

def bases := pools (ECFamilies.all1293 ++ DNewSets.First418.groups)
theorem count : bases.length = 3593 := by decide
theorem distinct : bases.Nodup := by
  apply LiveFamilies.unique_of_sorted
  decide +kernel
theorem pinned {v : List Nat} (h : v ∈ bases) : v ∈ survivorPools := GPU12Families.pinned h
theorem no_solution {v : List Nat} (hv : v ∈ bases) {q : Nat} (hq : q.Prime)
    (hf : q ∉ (forced39++v).toFinset) {P Q : Finset Nat} (hP : ∀ p ∈ P,p.Prime)
    (hQ : ∀ p ∈ Q,p.Prime) (hu : P ∪ Q = (forced39++v).toFinset ∪ {q}) :
    (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ p ∈ Q,(p:ℚ)⁻¹) ≠ 1 := GPU12Families.no_solution hv hq hf hP hQ hu

#print axioms count
#print axioms distinct
#print axioms pinned
#print axioms no_solution

theorem distinct_supports : (bases.map CombinedFamilies.support).Nodup :=
  (RegistryCounts.audit distinct (fun _ => pinned)).1
theorem support_card {v : List Nat} (h : v ∈ bases) : (CombinedFamilies.support v).card=59 :=
  UpstreamValidity.support_card (pinned h)
def remaining := survivorPools.toFinset \ bases.toFinset
theorem remaining_count : remaining.card=105 := by
  simpa only [remaining,count] using (RegistryCounts.audit distinct (fun _ => pinned)).2.2
theorem sixtyone_of_remaining (pairs : PairSectorEmpty)
    (residual : ∀ v ∈ remaining, CertifiedKill.excludesFamily v)
    {P Q : Finset Nat} (hp : ∀ p ∈ P,p.Prime) (hq : ∀ q ∈ Q,q.Prime)
    (he : (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ q ∈ Q,(q:ℚ)⁻¹) = 1) : 61 ≤ (P∪Q).card :=
  CertifiedKill.sixtyone_of_registry bases (fun _ hv => @no_solution _ hv) pairs residual hp hq he

#print axioms support_card
#print axioms distinct_supports
#print axioms remaining_count
#print axioms sixtyone_of_remaining

theorem solution_in_remaining {P Q : Finset Nat} (hp : ∀ p ∈ P,p.Prime) (hq : ∀ p ∈ Q,p.Prime)
    (he : (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ p ∈ Q,(p:ℚ)⁻¹) = 1) (hc : (P∪Q).card=60) :
    ∃ m ∈ P∪Q, (∀ p ∈ P∪Q,p ≤ m) ∧ 2 ≤ mass ((P∪Q).erase m) ∧
      ∃ v ∈ remaining, (P∪Q).erase m=(forced39++v).toFinset :=
  CertifiedKill.localize_sixty bases (fun _ h => @no_solution _ h) hp hq he hc

theorem sixtyone_of_single_remaining (residual : ∀ v ∈ remaining,CertifiedKill.excludesFamily v)
    {P Q : Finset Nat} (hp : ∀ p ∈ P,p.Prime) (hq : ∀ q ∈ Q,q.Prime)
    (he : (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ q ∈ Q,(q:ℚ)⁻¹) = 1) : 61 ≤ (P∪Q).card :=
  sixtyone_of_remaining PairBits.CoreSearch.Numerical.pair_sector_empty_fast residual hp hq he

#print axioms solution_in_remaining
#print axioms sixtyone_of_single_remaining

end TailCertificate.GPU12Families.First3593

