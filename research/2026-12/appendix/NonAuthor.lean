import Frame5

open Finset Erdos307 Erdos307.Next61

/-- The two fresh primes may be arbitrarily large and may occur on either side. -/
theorem independent_frame_five {P Q : Finset ℕ} {u v : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (eq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (support : P ∪ Q = (Scenario283.seed ∪ {u}) ∪ {v})
    (h₁ : u ∉ Scenario283.seed) (h₂ : v ∉ Scenario283.seed) (hne : u ≠ v) :
    1086 < u ∧ 1086 < v ∧ (u ≤ 1500 → u = 1087 ∨ u = 1471) := by
  obtain ⟨hu,hv⟩ := FrameFive.both_above hp hq eq support h₁ h₂ hne
  refine ⟨hu,hv,?_⟩
  intro hl
  simpa [FrameFive.pending] using FrameFive.small_end hp hq eq support h₁ h₂ hne hl

/-- Disjoint auxiliary blocks, odd q,m, and the three prescribed product identities. -/
theorem independent_double_half {A B : Finset ℕ} {q m y : ℕ}
    (pa : ∀ x ∈ A, Nat.Prime x) (pb : ∀ x ∈ B, Nat.Prime x)
    (disjoint : Disjoint A B) (pq : Nat.Prime q) (py : Nat.Prime y)
    (h₂q : 2 ≠ q) (h₂y : 2 ≠ y) (hqy : q ≠ y) (oq : Odd q) (om : Odd m)
    (first : dprod A + 2 = (q + 2) * m)
    (second : dprod B = (q + 2) * m + 2)
    (last : y + 2 = (q + 2) * m^2) :
    ((∑ p ∈ ({2,q,y}:Finset ℕ), (p:ℚ)⁻¹) * (∑ x ∈ A ∪ B, (x:ℚ)⁻¹) = 1) ↔
    (csum A + q = q*m ∧ csum B = q*(m+1)) ∨
    (csum A + q + 2 = (2*q+2)*m ∧ csum B + 2 + 2*m = q) :=
  Erdos307.DoubleHalf.prime_tables_iff pa pb disjoint pq py h₂q h₂y hqy oq om first second last

#print axioms independent_frame_five
#print axioms independent_double_half
