import Erdos307.Pratt
import Erdos307.TailAudit.ModExp

namespace TailCertificate

theorem pow_one_iff (p a k n : ℕ) (h : n < 2^k) :
    (a : ZMod p)^n = 1 ↔ modExp a p k n = 1 % p := by
  calc
    _ ↔ ((a^n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simp only [Nat.cast_pow, Nat.cast_one]
    _ ↔ a^n % p = 1 % p := ZMod.natCast_eq_natCast_iff' _ _ _
    _ ↔ _ := by rw [modExp_correct _ _ _ _ h]

def powersOK (p a k : ℕ) (L : List ℕ) : Bool :=
  decide (modExp a p k (p-1) = 1%p) &&
    L.all fun q => decide (modExp a p k ((p-1)/q) ≠ 1%p)

/-- The instantiated modular powers are reduced inside Lean's kernel by binary squaring. -/
theorem fastPratt (p a k : ℕ) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime)
    (hprod : L.prod = p-1) (hb : p-1 < 2^k) (hok : powersOK p a k L = true) :
    p.Prime := by
  obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp hok
  apply Erdos307.pratt p a L hL hprod
  · exact (pow_one_iff p a k (p-1) hb).2 (of_decide_eq_true h)
  · intro q hq heq
    have hk := Nat.lt_of_le_of_lt (Nat.div_le_self (p-1) q) hb
    exact (of_decide_eq_true (List.all_eq_true.mp hs q hq)) ((pow_one_iff p a k _ hk).1 heq)

end TailCertificate
