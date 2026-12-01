import Erdos307.TailAudit.CombinedFamilies
import Mathlib.Data.List.Sort

namespace TailCertificate.CombinedFamilies
open Erdos307
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 2048

def support (v : List Nat) := (forced39++v).toFinset

private def canonical (v : List Nat) : Bool :=
  decide ((forced39++v).IsChain (· < ·) ∧ (forced39++v).length = 59)

private theorem checked : pools.all canonical = true := by decide +kernel

private theorem shape {v : List Nat} (hv : v ∈ pools) :
    (forced39++v).Pairwise (· < ·) ∧ (forced39++v).length = 59 := by
  have h := of_decide_eq_true (List.all_eq_true.mp checked v hv)
  exact ⟨List.isChain_iff_pairwise.mp h.1,h.2⟩

theorem support_card {v : List Nat} (hv : v ∈ pools) : (support v).card = 59 :=
  (List.toFinset_card_of_nodup (shape hv).1.nodup).trans (shape hv).2

theorem distinct_supports : (pools.map support).Nodup := by
  apply distinct.map_on
  intro u hu v hv he
  apply List.append_cancel_left (as := forced39)
  apply (shape hu).1.eq_of_mem_iff (shape hv).1
  intro q
  change (forced39++u).toFinset = (forced39++v).toFinset at he
  simpa only [List.mem_toFinset] using (show q ∈ (forced39++u).toFinset ↔
    q ∈ (forced39++v).toFinset by rw [he])

def remainingPools := survivorPools.toFinset \ pools.toFinset

private theorem upstream_distinct : survivorPools.Nodup := by
  apply List.Nodup.of_map NewFactor.code
  apply List.Pairwise.nodup (r := (· < ·))
  apply List.isChain_iff_pairwise.mp
  decide +kernel

private theorem upstream_length : survivorPools.length = 3698 := by decide +kernel

theorem remaining_count : remainingPools.card = 2430 := by
  have hs : pools.toFinset ⊆ survivorPools.toFinset :=
    fun _ h => List.mem_toFinset.mpr (pinned (List.mem_toFinset.mp h))
  rw [remainingPools,Finset.card_sdiff_of_subset hs,List.toFinset_card_of_nodup upstream_distinct,
      List.toFinset_card_of_nodup distinct,upstream_length,count]

#print axioms support_card
#print axioms distinct_supports
#print axioms remaining_count
end TailCertificate.CombinedFamilies
