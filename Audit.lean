import JSP307
#check Erdos307.TwoDomain.Progress3698.counts
#print Erdos307.TwoDomain.Progress3698.counts
#print axioms Erdos307.TwoDomain.Progress3698.counts
#check Erdos307.TwoDomain.Progress3698.distinct
#print Erdos307.TwoDomain.Progress3698.distinct
#print axioms Erdos307.TwoDomain.Progress3698.distinct
#check Erdos307.TwoDomain.Progress3698.closed_excludes
#print Erdos307.TwoDomain.Progress3698.closed_excludes
#print axioms Erdos307.TwoDomain.Progress3698.closed_excludes
#check Erdos307.TwoDomain.Progress3698.rest_spec
#print Erdos307.TwoDomain.Progress3698.rest_spec
#print axioms Erdos307.TwoDomain.Progress3698.rest_spec
#check Erdos307.TwoDomain.Progress3698.rest_card
#print Erdos307.TwoDomain.Progress3698.rest_card
#print axioms Erdos307.TwoDomain.Progress3698.rest_card
#check Erdos307.TwoDomain.Progress3698.solution_in_rest
#print Erdos307.TwoDomain.Progress3698.solution_in_rest
#print axioms Erdos307.TwoDomain.Progress3698.solution_in_rest
#check Erdos307.TwoDomain.Progress3698.sixtyone_of_rest
#print Erdos307.TwoDomain.Progress3698.sixtyone_of_rest
#print axioms Erdos307.TwoDomain.Progress3698.sixtyone_of_rest
#check Erdos307.erdos307_sixtyone
#print Erdos307.erdos307_sixtyone
#print axioms Erdos307.erdos307_sixtyone

-- Apply the theorem directly to the original prime-set hypotheses.
example (P Q : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    61 ≤ (P ∪ Q).card :=
  Erdos307.erdos307_sixtyone hp hq h
