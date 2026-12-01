import Erdos307.TailAudit.Row261.Arith
import Erdos307.TailAudit.Split
import Erdos307.TailAudit.GridFamily
import Erdos307.KillData

namespace TailCertificate.Row261
open Erdos307
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def record : GridRow where
  id := 261
  terms := forced39 ++ pool
  d := d
  plus := plus
  minus := minus
  linked := by decide
  excluded := all_tails

def base : Finset Nat := record.terms.toFinset

theorem pinned : survivorPools[260]? = some pool := by decide +kernel
theorem base_card : base.card = 59 := by decide
theorem base_primes : ∀ p ∈ base, p.Prime := by
  intro p hp
  have h : record.terms.all (fun x => decide x.Prime) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_toFinset.mp hp))

theorem d_eq : dprod base = d := by
  change (record.terms.toFinset.prod fun p => p) = _
  rw [List.prod_toFinset _ record.linked.1]
  simpa using record.linked.2.1

theorem plus_eq : csum base + 2*dprod base = plus := by
  unfold csum
  rw [d_eq]
  change record.terms.toFinset.sum (fun p => d / p) + 2*d = plus
  rw [List.sum_toFinset _ record.linked.1]
  exact record.linked.2.2.1

/-- Every partition fails the exact integer identity, with no window restriction. -/
theorem all_splits (T : Finset Nat) (hs : T ⊆ base) :
    csum T * csum (base \ T) + dprod T * dprod T ≠ dprod base :=
  split_excluded base_primes hs d_eq plus_eq record.linked.2.2.2 all_tails

private theorem split_prod {T : Finset Nat} (hs : T ⊆ base) :
    dprod base = dprod T * dprod (base \ T) := by
  have hu : T ∪ (base \ T) = base := by ext x; simp; tauto_set
  rw [← dprod_union_disjoint (Finset.disjoint_sdiff : Disjoint T (base \ T)), hu]

/-- The exact small-ratio identity tested by Stage A fails on every split. -/
theorem small_splits (T : Finset Nat) (hs : T ⊆ base)
    (hsmall : dprod T ^ 2 * 2^40 ≤ dprod base) :
    csum T * csum (base \ T) ≠ dprod T * (dprod (base \ T) - dprod T) := by
  have hprod := split_prod hs
  have hpos := dprod_pos (fun p hp => base_primes p (hs hp))
  have hle : dprod T ≤ dprod (base \ T) := by
    by_contra! hn
    have hlt := Nat.mul_lt_mul_of_pos_left hn hpos
    rw [← hprod] at hlt
    rw [pow_two] at hsmall
    omega
  intro he
  apply all_splits T hs
  rw [he, ← Nat.mul_add, Nat.sub_add_cancel hle, ← hprod]

theorem no_cycle_low : ¬ CycleLow base := by
  rintro ⟨T,hs,q,_,_,hb,he,_⟩
  apply all_splits T hs
  rw [split_prod hs, hb, he]
  ring

theorem no_solution {q : Nat} (hq : q.Prime) (hf : q ∉ base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  record.no_solution hq hf hp ht hu

end TailCertificate.Row261
