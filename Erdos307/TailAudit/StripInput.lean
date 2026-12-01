import Erdos307.TailAudit.Family
import Erdos307.TailAudit.CRT

namespace TailCertificate.StripInput
open Erdos307

/-- The two nonnegative roots and the size restriction used by the strip. -/
theorem of_product {S P Q : Finset Nat} {q d A B : Nat}
    (hS : ∀ p ∈ S,p.Prime) (hq : q.Prime) (hf : q ∉ S)
    (hp : ∀ p ∈ P,p.Prime) (ht : ∀ p ∈ Q,p.Prime) (hu : P∪Q=S∪{q})
    (hd : dprod S=d) (ha : csum S+2*dprod S=A) (hab : A=B+4*d)
    (eqn : (∑ p ∈ P,(p:ℚ)⁻¹)*(∑ r ∈ Q,(r:ℚ)⁻¹)=1) :
    2≤q ∧ ∃ x y : Nat, x<A ∧ x*x=A*q+d ∧ y*y=B*q+d := by
  have h₁ : (dprod P : ℚ) ≠ 0 := by exact_mod_cast (dprod_pos hp).ne'
  have h₂ : (dprod Q : ℚ) ≠ 0 := by exact_mod_cast (dprod_pos ht).ne'
  rw [recipSum_eq P hp,recipSum_eq Q ht] at eqn
  obtain ⟨f,g⟩ := solution_structure (rigidity_coprime P hp) (rigidity_coprime Q ht)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) eqn
  obtain ⟨u,v,uv,_,less,hsq⟩ := lvl60_factor_ab hS hq hf (solution_disjoint hp ht g) hu f g
  rw [ha] at less hsq
  rw [hd] at uv hsq
  exact ⟨hq.two_le,nat_tail_of_products hab uv less hsq⟩

theorem x_unit {p q x d A : Nat} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hpd : p∣d) (hpa : p.Coprime A) (hx : x*x=A*q+d) : p.Coprime x := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hprod : p∣A*q+d := hx ▸ dvd_mul_of_dvd_left h x
  have hq' := (Nat.dvd_add_iff_left hpd).mpr hprod
  rcases hp.dvd_mul.mp hq' with hA | hQ
  · exact (hp.coprime_iff_not_dvd.mp hpa) hA
  · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hQ)

private theorem cancel_sum {m x z : Nat} (hu : m.Coprime (x+z))
    (hs : x*x ≡ z*z [MOD m]) : x ≡ z [MOD m] := by
  apply Nat.ModEq.cancel_right_of_coprime hu
  calc
    x*(x+z) = x*x+x*z := by ring
    _ ≡ z*z+x*z [MOD m] := hs.add_right _
    _ = z*(x+z) := by ring

/-- Opposite residues have the same square, including for a composite modulus. -/
private theorem square_of_opposites {m u v : Nat} (h : u+v ≡ 0 [MOD m]) :
    u*u ≡ v*v [MOD m] := by
  have hu : u*u+u*v ≡ 0 [MOD m] := by simpa [Nat.mul_add] using h.mul_left u
  have hv : v*v+u*v ≡ 0 [MOD m] := by simpa [Nat.add_mul,Nat.add_comm] using h.mul_right v
  exact Nat.ModEq.add_right_cancel' (u*v) (hu.trans hv.symm)

/-- The two signs of a unit exhaust the local square congruence modulo p². -/
theorem signed_square {p u v y : Nat} (hp : p.Prime) (hu : p.Coprime (2*u))
    (opp : u+v ≡ 0 [MOD p*p]) (hs : y*y ≡ u*u [MOD p*p]) :
    y ≡ u [MOD p*p] ∨ y ≡ v [MOD p*p] := by
  have cancel (z : Nat) (hn : ¬p∣y+z) (hy : y*y ≡ z*z [MOD p*p]) : y ≡ z [MOD p*p] :=
    cancel_sum ((hp.coprime_iff_not_dvd.mpr hn).mul_left (hp.coprime_iff_not_dvd.mpr hn)) hy
  by_cases h : p∣y+u
  · right; apply cancel v _ (hs.trans (square_of_opposites opp))
    intro hv
    have hsum : p∣u+v := (dvd_mul_right p p).trans (Nat.modEq_zero_iff_dvd.mp opp)
    have hh : p∣(y+v)+2*u := by
      rw [show (y+v)+2*u=(y+u)+(u+v) by ring]
      exact dvd_add h hsum
    exact (hp.coprime_iff_not_dvd.mp hu) ((Nat.dvd_add_iff_right hv).mpr hh)
  · exact Or.inl (cancel u h hs)

/-- The conic imposes one of the two slope signs at each odd prime of the base. -/
theorem slope {p r x y q d A B : Nat} (hp : p.Prime) (hpr : p.Coprime (2*r))
    (hr : r≤p*p) (hd : p∣d) (hA : p.Coprime A) (hu : p.Coprime x)
    (hab : A=B+4*d) (hx : x*x=A*q+d) (hy : y*y=B*q+d)
    (root : A*(r*r) ≡ B [MOD p*p]) :
    y ≡ r*x [MOD p*p] ∨ y ≡ (p*p-r)*x [MOD p*p] := by
  have relation : A*(y*y)=B*(x*x)+4*(d*d) := by rw [hx,hy,hab]; ring
  have hd2 : p*p ∣ 4*(d*d) := dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd) _
  have raw : A*(y*y) ≡ B*(x*x) [MOD p*p] := by
    rw [relation]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd2).add_left (B*(x*x))
  have sq : y*y ≡ (r*x)*(r*x) [MOD p*p] := by
    apply Nat.ModEq.cancel_left_of_coprime (hA.mul_left hA)
    calc
      A*(y*y) ≡ B*(x*x) [MOD p*p] := raw
      _ ≡ (A*(r*r))*(x*x) [MOD p*p] := root.symm.mul_right _
      _ = A*((r*x)*(r*x)) := by ring
  have opp : r*x+(p*p-r)*x ≡ 0 [MOD p*p] := by
    rw [←Nat.add_mul,Nat.add_sub_of_le hr]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  exact signed_square hp (by simpa only [←Nat.mul_assoc] using hpr.mul_right hu) opp sq

#print axioms of_product
#print axioms x_unit
#print axioms slope
end TailCertificate.StripInput
