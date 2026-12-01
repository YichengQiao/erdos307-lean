import Erdos307.KillAudit.Core

namespace CertifiedKill
open Erdos307

def excludesFamily (V : List Nat) : Prop :=
  ∀ {q : Nat}, q.Prime → q ∉ (forced39++V).toFinset →
    ∀ {P Q : Finset Nat}, (∀ p ∈ P,p.Prime) → (∀ p ∈ Q,p.Prime) →
    P ∪ Q = (forced39++V).toFinset ∪ {q} →
    (∑ p ∈ P,(p:ℚ)⁻¹) * (∑ p ∈ Q,(p:ℚ)⁻¹) ≠ 1

theorem tail_of_cycle {S U : Finset Nat} {q : Nat} (hS : ∀ p ∈ S,p.Prime)
    (hq : q.Prime) (hf : q ∉ S) (hU : U = S ∪ {q}) (hcycle : IsCycle U) :
    TailArith S q := by
  obtain ⟨P,Q,hdisj,hu,h1,h2⟩ := hcycle
  obtain ⟨a,b,hprod,hpos,hlt,hsq⟩ := lvl60_factor_ab hS hq hf hdisj (hu.trans hU) h1 h2
  refine ⟨(a : ℤ)+b,(a : ℤ)-b,by exact_mod_cast hpos,by exact_mod_cast hlt,by exact_mod_cast hsq,?_⟩
  have hmul : (a:ℤ)*b = dprod S*q := by exact_mod_cast hprod
  have hplus : ((a:ℤ)+b)^2 = ((csum S:ℤ)+2*dprod S)*q+dprod S := by exact_mod_cast hsq
  nlinarith [hmul,hplus]

/-- Full-family exclusions can be used directly. This assembly has no
large-ratio q-sieve among its hypotheses. -/
theorem sixtyone_of_families (hpair : PairSectorEmpty) (htree : covers pool99 20 0 [])
    (hrows : ∀ V ∈ survivorPools, excludesFamily V)
    {P Q : Finset Nat} (hP : ∀ p ∈ P,p.Prime) (hQ : ∀ p ∈ Q,p.Prime)
    (heq : (∑ p ∈ P,(p:ℚ)⁻¹) * (∑ p ∈ Q,(p:ℚ)⁻¹) = 1) : 61 ≤ (P ∪ Q).card := by
  have h60 := erdos307_sixty hP hQ heq
  by_contra! hlt
  have hc : (P∪Q).card = 60 := by omega
  have h2 := two_mem_of_solution hP hQ heq hc
  let U := P ∪ Q
  have hU : ∀ r ∈ U,r.Prime := fun r hr => (Finset.mem_union.mp hr).elim (hP r) (hQ r)
  have hne : U.Nonempty := ⟨2,h2⟩
  let q := U.max' hne
  have hq : q ∈ U := Finset.max'_mem U hne
  have hmax : ∀ r ∈ U,r≤q := fun r hr => Finset.le_max' U r hr
  let S := U.erase q
  have hcyc : IsCycle U := cycle_of_solution hP hQ heq
  by_cases hmass : mass S < 2
  · exact hpair U hU hc q hq hmax hmass hcyc
  have hm := le_of_not_gt hmass
  have hSp : ∀ r ∈ S,r.Prime := fun r hr => hU r (Finset.mem_of_mem_erase hr)
  have hcard : S.card = 59 := by
    change (U.erase q).card = 59
    rw [Finset.card_erase_of_mem hq,show U.card=60 from hc]
  have hf : q ∉ S := Finset.notMem_erase q U
  have hu : U = S ∪ {q} := by
    rw [Finset.union_comm,Finset.singleton_union]
    exact (Finset.insert_erase hq).symm
  obtain ⟨V,hV,hSV,hnd⟩ := window_pool hSp hcard hm
  rcases htree V hV with ⟨c,hkill⟩ | hsurv
  · have hT : 2*dprod S ≤ csum S := by
      have hd : (0:ℚ)<dprod S := by exact_mod_cast dprod_pos hSp
      have h : (2:ℚ) ≤ (csum S:ℚ) / dprod S := by rw [← recipSum_eq S hSp]; exact hm
      exact_mod_cast (le_div_iff₀ hd).mp h
    exact leafKilled_notTail hSV hnd hT hkill q (tail_of_cycle hSp (hU q hq) hf hu hcyc)
  · rw [hSV] at hf hu
    exact hrows V hsurv (hU q hq) hf hP hQ hu heq

end CertifiedKill
