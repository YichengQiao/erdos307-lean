import Erdos307.PairAudit.CoreDFS

namespace PairBits.CoreSearch
open Erdos307 Finset
set_option maxRecDepth 8192

def forcedSmall : List Nat := (List.range 104).filter Nat.Prime
def options : List Nat := (List.range 1588).filter (fun p => decide (103 < p ∧ p.Prime))

theorem mem_prefix {p : Nat} : p ∈ forcedSmall ↔ p.Prime ∧ p ≤ 103 := by
  simp only [forcedSmall,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hb,hp⟩
    exact ⟨hp,by omega⟩
  · rintro ⟨hp,hb⟩
    exact ⟨by omega,hp⟩

theorem mem_options {p : Nat} : p ∈ options ↔ 103 < p ∧ p.Prime ∧ p ≤ 1587 := by
  simp only [options,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hb,hlo,hh⟩
    exact ⟨hlo,hh,by omega⟩
  · rintro ⟨hlo,hh,hb⟩
    exact ⟨by omega,hlo,hh⟩

theorem options_sorted : options.Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem options_pos {p : Nat} (hp : p ∈ options) : 0<p := (mem_options.mp hp).2.1.pos

/-- Each actual subcritical support supplies exactly the 31 variable core
primes and a larger penultimate prime in the finite array. -/
theorem actual_core {U : Finset Nat} (hp : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    (hcy : IsCycle U) (h2 : 2 ≤ mass U) {m r : Nat} (hm : m ∈ U) (hr : r ∈ U.erase m)
    (hrm : r < m) (hrmax : ∀ p ∈ U.erase m,p≤r) :
    let C := (U.erase m).erase r
    ∃ v : List Nat, (v++[r]).Sublist options ∧ v.length=31 ∧
      (forcedSmall++v).Pairwise (· < ·) ∧ (forcedSmall++v).toFinset=C ∧ weight C=isum forcedSmall+isum v := by
  classical
  dsimp only
  let C := (U.erase m).erase r
  let v := options.filter (fun p => decide (p ∈ C))
  have hvr : ∀ p ∈ v,p ∈ options ∧ p ∈ C := by intro p h; simpa [v] using h
  have hvs : v.Pairwise (· < ·) := options_sorted.filter _
  have hhi := PairBits.Global.runner_up_le hp hc h2 hm hr hrm
  have hlo := PairBits.Global.runner_up_ge hp hc hm hrmax
  have hrOpt : r ∈ options := mem_options.mpr ⟨by omega,hp r (mem_of_mem_erase hr),hhi⟩
  have hSmall {p : Nat} (h : p ∈ forcedSmall) : p ∈ C :=
    PairBits.Global.cycle_forced_core hp hc hcy hm hrm hrmax (mem_prefix.mp h).1 (mem_prefix.mp h).2
  have hPair : (forcedSmall++v).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_lt_range.filter _,hvs,?_⟩
    intro x hx y hy
    have h₁ := (mem_prefix.mp hx).2
    have h₂ := (mem_options.mp (hvr y hy).1).1
    omega
  have hu : (forcedSmall++v).toFinset=C := by
    ext p
    rw [List.mem_toFinset,List.mem_append]
    constructor
    · rintro (h | h)
      · exact hSmall h
      · exact (hvr p h).2
    · intro h
      have hh := mem_erase.mp h
      have hprime := hp p (mem_of_mem_erase hh.2)
      by_cases hb : p ≤ 103
      · exact Or.inl (mem_prefix.mpr ⟨hprime,hb⟩)
      · right
        have hopt : p ∈ options := mem_options.mpr ⟨Nat.lt_of_not_ge hb,hprime,(hrmax p hh.2).trans hhi⟩
        simpa [v,hopt,h]
  have cv : C.card=58 := by simp only [C,card_erase_of_mem hr,card_erase_of_mem hm,hc]
  have clen : v.length=31 := by
    rw [←hu,List.toFinset_card_of_nodup hPair.nodup,List.length_append,show forcedSmall.length=27 by decide] at cv
    omega
  have hvrSorted : (v++[r]).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hvs,by simp,?_⟩
    intro p hpv y hy
    have he := List.mem_singleton.mp hy
    subst y
    have hh := mem_erase.mp (hvr p hpv).2
    exact lt_of_le_of_ne (hrmax p hh.2) hh.1
  have hsub := sublist_of_pairwise_lt hvrSorted options_sorted (by
    intro p hpv
    rcases List.mem_append.mp hpv with h | h
    · exact (hvr p h).1
    · exact (List.mem_singleton.mp h) ▸ hrOpt)
  refine ⟨v,hsub,clen,hPair,hu,?_⟩
  change weight C=_
  rw [←hu,weight,List.sum_toFinset _ hPair.nodup]
  simp [isum]

#print axioms actual_core
end PairBits.CoreSearch
