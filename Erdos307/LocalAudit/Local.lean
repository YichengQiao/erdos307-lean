import Erdos307.PairForm

namespace TailCertificate.Local
open Erdos307

private theorem prod_dvd_iff {S : Finset Nat} (hS : ∀ p ∈ S, p.Prime) (n : Nat) :
    dprod S ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun q => q) hp) h
  · apply Finset.prod_dvd_of_isRelPrime
    intro i hi j hj hij
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS i hi) (hS j hj)).mpr hij)

private theorem csum_remainder {S : Finset Nat} (hS : ∀ p ∈ S, p.Prime) {p : Nat} (hp : p ∈ S) :
    ∃ z, csum S = dprod S / p + p*z := by
  let t := ∑ r ∈ S.erase p, dprod S / r
  have ht : p ∣ t := by
    apply Finset.dvd_sum
    intro r hr
    obtain ⟨hrp,hr⟩ := Finset.mem_erase.mp hr
    rw [dprod_div S hr (hS r hr).pos]
    exact Finset.dvd_prod_of_mem (fun x => x) (Finset.mem_erase.mpr ⟨Ne.symm hrp,hp⟩)
  obtain ⟨k,hk⟩ := ht
  refine ⟨k,?_⟩
  change (∑ r ∈ S, dprod S / r) = _
  rw [←Finset.add_sum_erase S (fun r => dprod S / r) hp]
  change _ + t = _
  rw [hk]

/-- On the selected side a prime forces the other cofactor sum to vanish.
On the opposite side its own cofactor sum reduces to the complementary product. -/
def localTests (A C : Finset Nat) : Prop :=
  (∀ p ∈ A, p ∣ csum C) ∧
  (∀ p ∈ C, p ∣ dprod A ^ 2 + csum A * (dprod C / p))

theorem all_tests_iff_dvd {A C : Finset Nat}
    (hA : ∀ p ∈ A, p.Prime) (hC : ∀ p ∈ C, p.Prime) :
    localTests A C ↔ dprod (A ∪ C) ∣ dprod A ^ 2 + csum A * csum C := by
  have hU : ∀ p ∈ A ∪ C, p.Prime := fun p hp => (Finset.mem_union.mp hp).elim (hA p) (hC p)
  rw [prod_dvd_iff hU]
  have left (p : Nat) (hp : p ∈ A) :
      p ∣ dprod A ^ 2 + csum A * csum C ↔ p ∣ csum C := by
    have hpa : p ∣ dprod A := Finset.dvd_prod_of_mem (fun q => q) hp
    have hcop : p.Coprime (csum A) := Nat.Coprime.of_dvd_left hpa (rigidity_coprime A hA).symm
    rw [Nat.dvd_add_right (dvd_pow hpa (by decide : 2 ≠ 0))]
    exact ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  have right (p : Nat) (hp : p ∈ C) :
      p ∣ dprod A ^ 2 + csum A * csum C ↔ p ∣ dprod A ^ 2 + csum A * (dprod C / p) := by
    obtain ⟨k,hk⟩ := csum_remainder hC hp
    have he : dprod A ^ 2 + csum A * csum C =
        (dprod A ^ 2 + csum A * (dprod C / p)) + p * (csum A * k) := by rw [hk]; ring
    rw [he,Nat.dvd_add_left (dvd_mul_right p _)]
  constructor
  · rintro ⟨hL,hR⟩ p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (left p h).mpr (hL p h)
    · exact (right p h).mpr (hR p h)
  · intro h
    exact ⟨fun p hp => (left p hp).mp (h p (Finset.mem_union_left _ hp)),
      fun p hp => (right p hp).mp (h p (Finset.mem_union_right _ hp))⟩

/-- In the interval (0,2D) the local tests detect the exact identity. -/
theorem all_tests_iff_identity {A C : Finset Nat}
    (hA : ∀ p ∈ A, p.Prime) (hC : ∀ p ∈ C, p.Prime)
    (hu : dprod A ^ 2 + csum A * csum C < 2 * dprod (A ∪ C)) :
    localTests A C ↔ dprod A ^ 2 + csum A * csum C = dprod (A ∪ C) := by
  rw [all_tests_iff_dvd hA hC]
  constructor
  · rintro ⟨k,hk⟩
    have hp : 0 < dprod A ^ 2 + csum A * csum C := by
      have := dprod_pos hA
      positivity
    cases k with
    | zero => simp_all
    | succ k =>
      cases k with
      | zero => simpa using hk
      | succ k => rw [Nat.mul_succ,Nat.mul_succ] at hk; omega
  · intro h; rw [h]

/-- The strict upper bound follows from the natural large-tail and mass bounds. -/
theorem identity_range {α β a b : Nat}
    (hsmall : 2*α^2 ≤ α*β) (hmass : (β*a + α*b)^2 < 6*(α*β)^2) :
    α^2 + a*b < 2*(α*β) := by
  have hh : 4*(α*β)*(a*b) ≤ (β*a + α*b)^2 := by
    rcases le_total (β*a) (α*b) with h | h
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
      nlinarith [congrArg (fun v : Nat => v*v) hz]
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
      nlinarith [congrArg (fun v : Nat => v*v) hz]
  have hd : (α*β)*(4*(a*b)) < (α*β)*(6*(α*β)) := by nlinarith
  have hc := Nat.lt_of_mul_lt_mul_left hd
  omega
/-- With a genuine partition, the positive small representative produces the crossed identities. -/
theorem all_tests_iff_crossed {A C : Finset Nat}
    (hA : ∀ p ∈ A, p.Prime) (hC : ∀ p ∈ C, p.Prime) (hd : Disjoint A C)
    (hu : dprod A ^ 2 + csum A * csum C < 2 * dprod (A ∪ C)) :
    localTests A C ↔ ∃ q : Nat, csum C = q * dprod A ∧ dprod C = q * csum A + dprod A := by
  constructor
  · intro h
    have hc := (all_tests_iff_identity hA hC hu).mp h
    rw [dprod_union_disjoint hd] at hc
    obtain ⟨q,hq⟩ := (prod_dvd_iff hA _).mpr h.1
    refine ⟨q,by simpa [Nat.mul_comm] using hq,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (dprod_pos hA)
    rw [←hc,hq]
    ring
  · rintro ⟨q,hc,hdp⟩
    apply (all_tests_iff_identity hA hC hu).mpr
    rw [dprod_union_disjoint hd,hc,hdp]
    ring

private theorem field_sum {S : Finset Nat} (hS : ∀ r ∈ S, r.Prime) {p : Nat}
    [Fact p.Prime] (hfree : p ∉ S) :
    (csum S : ZMod p) = (dprod S : ZMod p) * ∑ r ∈ S, (r : ZMod p)⁻¹ := by
  unfold csum
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrv : (r : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp ((Nat.coprime_primes (Fact.out : p.Prime) (hS r hr)).mpr (fun he => hfree (he ▸ hr)))
  have hdiv : r ∣ dprod S := Finset.dvd_prod_of_mem (fun q => q) hr
  have hmul : ((dprod S / r : Nat) : ZMod p) * r = (dprod S : ZMod p) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : Nat → ZMod p) (Nat.div_mul_cancel hdiv)
  simpa [mul_assoc,hrv] using congrArg (fun x : ZMod p => x * (r : ZMod p)⁻¹) hmul

/-- A prime outside the selected set gives a discrete-log-compatible modular equation. -/
theorem opposite_field_test {A C : Finset Nat}
    (hA : ∀ r ∈ A, r.Prime) (hd : Disjoint A C) {p : Nat} (hp : p ∈ C) [Fact p.Prime] :
    (p ∣ dprod A ^ 2 + csum A * (dprod C / p)) ↔
    (dprod A : ZMod p)^2 + (dprod A : ZMod p) * (↑(dprod C / p) : ZMod p) *
      (∑ r ∈ A, (r : ZMod p)⁻¹) = 0 := by
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  rw [field_sum hA (fun h => Finset.disjoint_left.mp hd h hp)]
  ring_nf

#print axioms all_tests_iff_crossed
#print axioms opposite_field_test
/-- An anchor subset places its entire squarefree product into the opposite cofactor sum. -/
theorem anchor_dvd {H A C : Finset Nat} (hA : ∀ p ∈ A, p.Prime) (hH : H ⊆ A)
    (ht : localTests A C) : dprod H ∣ csum C :=
  (prod_dvd_iff (fun p hp => hA p (hH hp)) _).mpr (fun p hp => ht.1 p (hH hp))

/-- At a selected prime, the opposite side gives a homogeneous modular subset sum. -/
theorem selected_field_test {C : Finset Nat} (hC : ∀ r ∈ C, r.Prime)
    {p : Nat} [Fact p.Prime] (hfree : p ∉ C) :
    p ∣ csum C ↔ (∑ r ∈ C, (r : ZMod p)⁻¹) = 0 := by
  have hc : p.Coprime (dprod C) := Nat.Coprime.prod_right (fun r hr =>
    (Nat.coprime_primes (Fact.out : p.Prime) (hC r hr)).mpr (fun he => hfree (he ▸ hr)))
  have hn : (dprod C : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hc
  rw [←ZMod.natCast_eq_zero_iff,field_sum hC hfree,mul_eq_zero]
  simp [hn]

#print axioms anchor_dvd
#print axioms selected_field_test
end TailCertificate.Local
