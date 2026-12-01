import Erdos307.TailAudit.ECBound
import Mathlib.NumberTheory.LucasPrimality

namespace TailCertificate

def hasECPoint (r q : Nat) (hr : Nat.Prime r) : Prop :=
  letI : Fact r.Prime := ⟨hr⟩
  ∃ (a b : ZMod r) (Q : (shortCurve a b).Point), Q ≠ 0 ∧ q • Q = 0

/-- Strong elliptic primality criterion requiring only the two-points-per-x bound. -/
theorem prime_of_ec_point (n q : Nat) (hn : 1 < n) (hq : q.Prime)
    (hbound : 2*Nat.sqrt n+1 < q)
    (h : ∀ r : ℕ, ∀ hr : r.Prime, r ∣ n → hasECPoint r q hr) : n.Prime := by
  by_contra hc
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  letI : Fact r.Prime := ⟨hr⟩
  have hle : r ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0<n) hc)
  obtain ⟨a,b,Q,hne,hkill⟩ := h r hr (Nat.minFac_dvd n)
  letI := Fintype.ofInjective (pointCode a b) (pointCode_injective a b)
  have ho : addOrderOf Q = q := by
    rcases (Nat.dvd_prime hq).mp (addOrderOf_dvd_of_nsmul_eq_zero hkill) with ho|ho
    · exfalso
      exact hne (AddMonoid.addOrderOf_eq_one_iff.mp ho)
    · exact ho
  have : q ≤ 2*r+1 := calc
    q = addOrderOf Q := ho.symm
    _ ≤ Nat.card (shortCurve a b).Point := addOrderOf_le_card
    _ ≤ 2*r+1 := point_card_le a b
  omega

end TailCertificate
