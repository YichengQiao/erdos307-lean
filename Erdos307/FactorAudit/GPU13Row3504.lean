import Erdos307.FactorAudit.Pinned
import Erdos307.TailAudit.Family

namespace NewFactor.GPU13Row3504
open Erdos307 TailCertificate

def r : NewFactor.Row := ⟨3504,[173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 257, 263, 271, 283, 307, 331],151806235373517412875649258182888580154614806485312641626818024168940089484743116294142228209209822393645820009710,607278121044007337345561558871247561442775528082026904181689862767689313467397022310834407496352211948279906272147,53179549937685842964526139693240824316302140776337674417766091928955528424557134265494659512922373696626233307,true,614582514491827170489650432295002636747⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
private theorem checked {r : NewFactor.Row} (hc : r.ok = true) (hl : r.link = true) {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 := by
  have hs : ∀ p ∈ r.base, p.Prime := by
    intro p h
    have hx : p ∈ P ∪ Q := hu ▸ Finset.mem_union_left _ h
    rcases Finset.mem_union.mp hx with hP | hQ
    · exact hp p hP
    · exact ht p hQ
  obtain ⟨hnd, hpv, hsum,hab⟩ := of_decide_eq_true hl
  have hd : dprod r.base = r.d := by
    change (r.terms.toFinset.prod fun p => p) = r.d
    rw [List.prod_toFinset _ hnd]
    simpa using hpv
  have ha : csum r.base + 2*dprod r.base = r.a := by
    unfold csum
    rw [hd]
    change r.terms.toFinset.sum (fun p => r.d / p) + 2*r.d = r.a
    rw [List.sum_toFinset _ hnd]
    exact hsum
  apply excludes_family hs hd ha hab _ hq hf hp ht hu
  intro t
  rintro ⟨x,y,_,hx,hy⟩
  cases hside : r.plus with
  | true =>
    apply no_int_root hc t x
    simp only [Row.coeff,hside,if_true,pow_two]
    exact_mod_cast hx
  | false =>
    apply no_int_root hc t y
    simp only [Row.coeff,hside,Bool.false_eq_true,if_false,pow_two]
    exact_mod_cast hy

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.GPU13Row3504
