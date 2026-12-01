import Erdos307.TailAudit.Family
import Erdos307.Level60Sectors

namespace TailCertificate
open Erdos307

/-- A putative split identity forces an integral tail, even before imposing
primality. The reduced numerator on the first side is coprime to its product. -/
theorem tail_of_split {α β a b A B D : Nat} (hα : 0 < α) (hβ : 0 < β)
    (hcop : α.Coprime a) (hd : α*β = D) (hc : A = B + 4*D)
    (ha : A = β*a + α*b + 2*D)
    (he : a*b + α*α = α*β) : ∃ q, NatTail A B D q := by
  have hdiv : α ∣ a*b := (Nat.dvd_add_iff_left (dvd_mul_right α α)).mpr
    (he ▸ dvd_mul_right α β)
  obtain ⟨q,hq⟩ := hcop.dvd_of_dvd_mul_left hdiv
  have hβeq : β = a*q + α := by
    apply Nat.eq_of_mul_eq_mul_left hα
    rw [← he, hq]
    ring
  have hbN : b ≤ β*a + α*b := by
    have h' := Nat.mul_le_mul_right b (show 1 ≤ α from hα)
    omega
  have hβD : β ≤ D := by
    have h' := Nat.mul_le_mul_right β (show 1 ≤ α from hα)
    simpa [hd] using h'
  have hD : 0 < D := hd ▸ Nat.mul_pos hα hβ
  refine ⟨q, nat_tail_of_products (a := b) (b := β) hc ?_ ?_ ?_⟩
  · rw [hq, ← hd]
    ring
  · omega
  · rw [ha, ← hd, hq, hβeq]
    ring

/-- Whenever the numerical certificate precludes the two squares, every
partition fails the additive, exact Stage A identity. -/
theorem split_excluded {S T : Finset Nat} (hS : ∀ p ∈ S, p.Prime) (hs : T ⊆ S)
    {D A B : Nat} (hd : dprod S = D) (ha : csum S + 2*dprod S = A)
    (hc : A = B + 4*D) (hex : ∀ q, ¬ NatTail A B D q) :
    csum T * csum (S \ T) + dprod T * dprod T ≠ dprod S := by
  intro he
  have hT : ∀ p ∈ T, p.Prime := fun p hp => hS p (hs hp)
  have hC : ∀ p ∈ S \ T, p.Prime := fun p hp => hS p (Finset.mem_sdiff.mp hp).1
  have hu : T ∪ (S \ T) = S := by ext x; simp; tauto_set
  have hdis : Disjoint T (S \ T) := Finset.disjoint_sdiff
  have hprod := dprod_union_disjoint hdis
  have hn := csum_union_eq hdis
  rw [hu] at hprod hn
  obtain ⟨q,hq⟩ := tail_of_split (dprod_pos hT) (dprod_pos hC)
    (rigidity_coprime T hT).symm (hprod.symm.trans hd) hc
    (by rw [← ha, hn, hd]) (he.trans hprod)
  exact hex q hq

end TailCertificate
