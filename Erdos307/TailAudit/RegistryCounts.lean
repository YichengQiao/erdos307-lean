import Erdos307.TailAudit.UpstreamValidity
import Erdos307.TailAudit.SupportCounts

namespace TailCertificate.RegistryCounts
open Erdos307

theorem upstream_count : survivorPools.toFinset.card=3698 := by
  have hsub : CombinedFamilies.pools.toFinset ⊆ survivorPools.toFinset :=
    fun _ h => List.mem_toFinset.mpr (CombinedFamilies.pinned (List.mem_toFinset.mp h))
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [←CombinedFamilies.remainingPools,CombinedFamilies.remaining_count,
    List.toFinset_card_of_nodup CombinedFamilies.distinct,CombinedFamilies.count] at h
  exact h.symm

theorem support_injective {u v : List Nat} (hu : u ∈ survivorPools) (hv : v ∈ survivorPools)
    (h : CombinedFamilies.support u=CombinedFamilies.support v) : u=v := by
  apply List.append_cancel_left (as := forced39)
  apply (UpstreamValidity.canonical hu).1.eq_of_mem_iff (UpstreamValidity.canonical hv).1
  intro p
  change (forced39++u).toFinset=(forced39++v).toFinset at h
  simpa only [List.mem_toFinset] using
    (show p ∈ (forced39++u).toFinset ↔ p ∈ (forced39++v).toFinset by rw [h])

theorem audit {bases : List (List Nat)} (hd : bases.Nodup) (hp : ∀ v ∈ bases,v ∈ survivorPools) :
    (bases.map CombinedFamilies.support).Nodup ∧
    (∀ v ∈ bases,(CombinedFamilies.support v).card=59) ∧
    (survivorPools.toFinset \ bases.toFinset).card=3698-bases.length := by
  have hs : bases.toFinset ⊆ survivorPools.toFinset :=
    fun _ h => List.mem_toFinset.mpr (hp _ (List.mem_toFinset.mp h))
  exact ⟨hd.map_on (fun _ hu _ hv => support_injective (hp _ hu) (hp _ hv)),
    fun v hv => UpstreamValidity.support_card (hp v hv),
    by rw [Finset.card_sdiff_of_subset hs,upstream_count,List.toFinset_card_of_nodup hd]⟩

#print axioms audit
end TailCertificate.RegistryCounts
