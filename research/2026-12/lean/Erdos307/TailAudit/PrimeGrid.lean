import Erdos307.TailAudit.Grid
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Commute

namespace TailCertificate

/-- For a certified prime coefficient, a proposed nonzero root and its negative
exhaust the residues. This is independent of how the proposed root was found. -/
theorem prime_classes {p r d v : Nat} (hp : p.Prime)
    (hr : 0 < r) (hrp : r < p) (hroot : r*r % p = d%p)
    (hv : v*v % p = d%p) : v % p ∈ [r, p-r] := by
  letI : Fact p.Prime := ⟨hp⟩
  have hmod : ((v*v : Nat) : ZMod p) = ((r*r : Nat) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hv.trans hroot.symm)
  simp only [Nat.cast_mul] at hmod
  have hpow : (v : ZMod p)^2 = (r : ZMod p)^2 := by simpa only [pow_two] using hmod
  have hneg : ((p-r : Nat) : ZMod p) = -(r : ZMod p) := by
    rw [Nat.cast_sub (Nat.le_of_lt hrp), ZMod.natCast_self, zero_sub]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpow with h | h
  · have hh := (ZMod.natCast_eq_natCast_iff' v r p).mp h
    exact Or.inl (hh.trans (Nat.mod_eq_of_lt hrp))
  · have he : (v : ZMod p) = ((p-r : Nat) : ZMod p) := by
      rw [hneg]
      exact h
    have hh := (ZMod.natCast_eq_natCast_iff' v (p-r) p).mp he
    exact Or.inr (hh.trans (Nat.mod_eq_of_lt (by omega)))

def NatTail (A B d q : Nat) : Prop :=
  ∃ x y : Nat, x < A ∧ x*x = A*q+d ∧ y*y = B*q+d

theorem prime_plus_excludes {A B d r : Nat} (hp : A.Prime) (hr : 0 < r) (hra : r < A)
    (hroot : r*r % A = d % A) (hg : gridOK A B d A A [r,A-r] = true)
    (q : Nat) : ¬ NatTail A B d q := by
  rintro ⟨x,y,hx,he,hy⟩
  have hclass := prime_classes hp hr hra hroot (square_residue (dvd_refl A) he)
  exact grid_sound hp.pos hx hclass hg he hy

theorem prime_minus_excludes {A B d r cap : Nat} (hp : B.Prime) (hr : 0 < r) (hrb : r < B)
    (hroot : r*r % B = d % B) (hcap : B*A+d < cap*cap)
    (hg : gridOK B A d cap B [r,B-r] = true) (q : Nat) : ¬ NatTail A B d q := by
  rintro ⟨x,y,hx,he,hy⟩
  have hc := other_lt hx he hy hcap
  have hclass := prime_classes hp hr hrb hroot (square_residue (dvd_refl B) hy)
  exact grid_sound hp.pos hc hclass hg hy he

end TailCertificate

