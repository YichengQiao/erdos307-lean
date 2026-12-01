import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Field.ZMod

namespace TailCertificate

def shortCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve.Affine R :=
  ⟨0, 0, 0, a, b⟩

/-- Encode an affine point by its x-coordinate and the order of y and -y.
The point at infinity gets a separate code. -/
def pointCode {p : Nat} [Fact p.Prime] (a b : ZMod p) :
    (shortCurve a b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x,decide (y.val ≤ (-y).val))

theorem pointCode_injective {p : Nat} [Fact p.Prime] (a b : ZMod p) :
    Function.Injective (pointCode a b) := by
  intro P Q h
  cases P with
  | zero => cases Q <;> simp_all [pointCode]
  | some x y hP =>
    cases Q with
    | zero => simp [pointCode] at h
    | some u v hQ =>
      have he : x = u ∧ decide (y.val ≤ (-y).val) = decide (v.val ≤ (-v).val) := by
        simpa [pointCode] using h
      obtain ⟨rfl,hs⟩ := he
      have eqsq (w : ZMod p) (hw : (shortCurve a b).Nonsingular x w) :
          w^2 = x^3+a*x+b := by
        simpa [shortCurve] using ((shortCurve a b).equation_iff x w).1 hw.1
      have hv : y = v := by
        rcases eq_or_eq_neg_of_sq_eq_sq y v ((eqsq y hP).trans (eqsq v hQ).symm) with h|h
        · exact h
        · rw [h,neg_neg] at hs
          have heq : (-v).val = v.val := by
            by_cases hl : (-v).val ≤ v.val <;> by_cases hr : v.val ≤ (-v).val <;>
              simp_all only [decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false] <;> omega
          exact h.trans (ZMod.val_injective p heq)
      subst v
      rfl

theorem point_card_le {p : Nat} [Fact p.Prime] (a b : ZMod p) :
    Nat.card (shortCurve a b).Point ≤ 2*p+1 := by
  letI := Fintype.ofInjective (pointCode a b) (pointCode_injective a b)
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (Option (ZMod p × Bool)) := Fintype.card_le_of_injective _ (pointCode_injective a b)
    _ = 2*p+1 := by simp [ZMod.card, Nat.mul_comm]

end TailCertificate
