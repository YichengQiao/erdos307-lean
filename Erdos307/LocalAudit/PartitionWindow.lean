import Erdos307.LocalAudit.MassWindow

namespace TailCertificate.Local.MassSplit
open Erdos307

def numerator (d : Nat) (H : Finset Nat) := ∑ p ∈ H,d/p
def weight (s : Nat) (H : Finset Nat) := ∑ p ∈ H,s/p

private theorem numerator_eq (H J : Finset Nat) :
    numerator (dprod H*dprod J) H = dprod J*csum H := by
  unfold numerator csum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hdiv : p ∣ dprod H := Finset.dvd_prod_of_mem (fun x : Nat => x) hp
  rw [Nat.mul_comm (dprod H),Nat.mul_div_assoc _ hdiv]

private theorem folded_band {d n s t e l h a b z w : Nat}
    (hs : 0 < s) (ht : 0 < t) (hd : 0 < d) (hz : 0 < z)
    (hab : a ≤ b) (hsum : n = a+b) (hid : d^2 = a*b+z*d) (hsmall : t*z ≤ d)
    (hr : d*w ≤ s*a ∧ s*a < d*(w+e))
    (hlhalf : 2*(d*(l+e-1)) ≤ s*n)
    (hlcert : t*(d*(l+e-1))*(s*n-d*(l+e-1))+(s*d)^2 ≤ t*(s*d)^2)
    (hrcert : (s*d)^2 ≤ (d*(h+1))*(s*n-d*(h+1))) : l ≤ w ∧ w ≤ h := by
  have hb : n-a=b := by omega
  apply quantized_band hs (by omega : 2*a ≤ n) hr.1 hr.2 _ _ hlhalf hlcert hrcert ht
  · rw [hb,hid]
    nlinarith only [Nat.mul_le_mul_right d hsmall,hid]
  · rw [hb,hid]
    have := Nat.mul_pos hz hd
    omega

/-- Every solution appears either in the finite tail interval or in one of the two
orientations of a binary partition in the certified closed window. -/
theorem solution_window {S P Q : Finset Nat} {q s t k e l h : Nat}
    (hq : q.Prime) (hfree : q ∉ S) (hP : ∀ p ∈ P,p.Prime) (hQ : ∀ p ∈ Q,p.Prime)
    (hU : P ∪ Q = S ∪ {q}) (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) = 1)
    (htk : t ≤ k) (hcut₁ : t*csum S+dprod S ≤ 2*dprod S*k)
    (hcut₂ : (t*csum S+dprod S)*k < dprod S*(k^2+t^2))
    (hs : 0 < s) (ht : 0 < t) (he : 0 < e) (hc : S.card ≤ e)
    (hlhalf : 2*(dprod S*(l+e-1)) ≤ s*csum S)
    (hlcert : t*(dprod S*(l+e-1))*(s*csum S-dprod S*(l+e-1))+(s*dprod S)^2 ≤ t*(s*dprod S)^2)
    (hrcert : (s*dprod S)^2 ≤ (dprod S*(h+1))*(s*csum S-dprod S*(h+1))) :
    q < k ∨ ∃ H ⊆ S,l ≤ weight s H ∧ weight s H ≤ h ∧
      ∃ z ∈ ({dprod H ^ 2,dprod (S \ H) ^ 2} : Finset Nat),
        dprod S^2 = numerator (dprod S) H * (csum S-numerator (dprod S) H) + z*dprod S := by
  rcases solution_split hq hfree hP hQ hU heq htk hcut₁ hcut₂ with hqk | ⟨A,C,hd,hu,hr,hid⟩
  · exact Or.inl hqk
  right
  have hS (p : Nat) (hp : p ∈ S) : p.Prime := by
    have hh : p ∈ P ∪ Q := hU ▸ Finset.mem_union_left _ hp
    exact (Finset.mem_union.mp hh).elim (hP p) (hQ p)
  have hA : A ⊆ S := hu ▸ Finset.subset_union_left
  have hC : C ⊆ S := hu ▸ Finset.subset_union_right
  have hD : dprod S = dprod A*dprod C := hu ▸ dprod_union_disjoint hd
  have hN : csum S = dprod C*csum A+dprod A*csum C := hu ▸ csum_union_eq hd
  have hNA : numerator (dprod S) A = dprod C*csum A := by rw [hD,numerator_eq]
  have hNC : numerator (dprod S) C = dprod A*csum C := by rw [hD,Nat.mul_comm,numerator_eq]
  have hpos : 0 < (dprod A)^2 := Nat.pow_pos (dprod_pos (fun p hp => hS p (hA hp)))
  have hrnd (H : Finset Nat) (h : H ⊆ S) : dprod S*weight s H ≤ s*numerator (dprod S) H ∧
      s*numerator (dprod S) H < dprod S*(weight s H+e) :=
    rounding_bounds H (dprod_pos hS) he ((Finset.card_le_card h).trans hc)
      (fun p hp => ⟨(hS p (h hp)).pos,Finset.dvd_prod_of_mem (fun x : Nat => x) (h hp)⟩)
  rcases le_total (dprod C*csum A) (dprod A*csum C) with han | hcn
  · have hh := hrnd A hA
    rw [hNA] at hh
    obtain ⟨hl,hh'⟩ := folded_band hs ht (dprod_pos hS) hpos han hN hid hr hh hlhalf hlcert hrcert
    refine ⟨A,hA,hl,hh',_,Finset.mem_insert_self _ _,?_⟩
    rw [hNA,hN,Nat.add_sub_cancel_left]
    exact hid
  · have hh := hrnd C hC
    rw [hNC] at hh
    rw [Nat.add_comm] at hN
    rw [Nat.mul_comm (dprod C*csum A)] at hid
    obtain ⟨hl,hh'⟩ := folded_band hs ht (dprod_pos hS) hpos hcn hN hid hr hh hlhalf hlcert hrcert
    have hdiff : S \ C = A := by rw [←hu,Finset.union_sdiff_cancel_right hd]
    refine ⟨C,hC,hl,hh',_,Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg (fun x => dprod x^2) hdiff.symm)),?_⟩
    rw [hNC,hN,Nat.add_sub_cancel_left]
    exact hid

#print axioms solution_window
end TailCertificate.Local.MassSplit
