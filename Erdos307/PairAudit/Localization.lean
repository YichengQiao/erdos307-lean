import Erdos307.PairAudit.PairClosedFast
import Erdos307.KillAudit.SurvivorReduction

namespace CertifiedKill
open Erdos307 Finset

/-- Localize the actual support of the given hypothetical solution. -/
theorem localize_sixty (known : List (List Nat)) (cert : ∀ v ∈ known,excludesFamily v)
    {P Q : Finset Nat} (hp : ∀ p ∈ P,p.Prime) (hq : ∀ p ∈ Q,p.Prime)
    (he : (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ p ∈ Q,(p:ℚ)⁻¹) = 1) (hc : (P∪Q).card=60) :
    ∃ m ∈ P∪Q, (∀ p ∈ P∪Q,p ≤ m) ∧ 2 ≤ mass ((P∪Q).erase m) ∧
      ∃ v ∈ survivorPools.toFinset \ known.toFinset, (P∪Q).erase m=(forced39++v).toFinset := by
  let U := P∪Q
  have hu : ∀ p ∈ U,p.Prime := fun p h => (mem_union.mp h).elim (hp p) (hq p)
  have hn : U.Nonempty := card_pos.mp (by change 0 < (P∪Q).card; omega)
  let m := U.max' hn
  have hm : m ∈ U := max'_mem U hn
  have hmax : ∀ p ∈ U,p ≤ m := fun p h => le_max' U p h
  have cy : IsCycle U := cycle_of_solution hp hq he
  have hs : 2 ≤ mass (U.erase m) := le_of_not_gt (fun h =>
    PairBits.CoreSearch.Numerical.pair_sector_empty_fast U hu hc m hm hmax h cy)
  refine ⟨m,hm,hmax,hs,?_⟩
  let S := U.erase m
  have hSp : ∀ p ∈ S,p.Prime := fun p h => hu p (mem_of_mem_erase h)
  have hcard : S.card=59 := by change (U.erase m).card=59; rw [card_erase_of_mem hm,show U.card=60 from hc]
  have hf : m ∉ S := notMem_erase m U
  have hU : U = S ∪ {m} := by rw [union_comm,singleton_union]; exact (insert_erase hm).symm
  obtain ⟨v,hv,hSv,hnd⟩ := window_pool hSp hcard hs
  rcases verified v hv with ⟨c,hkill⟩ | hsurv
  · have hT : 2*dprod S ≤ csum S := by
      have hd : (0:ℚ)<dprod S := by exact_mod_cast dprod_pos hSp
      have h : (2:ℚ) ≤ (csum S:ℚ) / dprod S := by rw [← recipSum_eq S hSp]; exact hs
      exact_mod_cast (le_div_iff₀ hd).mp h
    exact (leafKilled_notTail hSv hnd hT hkill m (tail_of_cycle hSp (hu m hm) hf hU cy)).elim
  · refine ⟨v,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hsurv,?_⟩,hSv⟩
    intro hk
    rw [hSv] at hf hU
    exact cert v (List.mem_toFinset.mp hk) (hu m hm) hf hp hq hU he

#print axioms localize_sixty
end CertifiedKill
