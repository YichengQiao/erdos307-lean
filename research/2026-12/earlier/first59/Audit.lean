import Next61Opp.First59

open Finset

example {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (he : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hc : ((Finset.range 278).filter Nat.Prime) ⊆ P ∪ Q) :
    (P ∪ Q).card ≠ 61 :=
  Erdos307.Next61.TwoTail.first59_excluded hP hQ he hc

#check Erdos307.Next61.TwoTail.first59_excluded
#print axioms Erdos307.Next61.TwoTail.first59_excluded
