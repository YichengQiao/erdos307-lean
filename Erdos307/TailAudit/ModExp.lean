import Std

namespace TailCertificate

/-- Binary exponentiation with explicit bit budget. Only the least significant
bits are examined; the correctness lemma bounds the exponent by the budget. -/
def modExp (a p : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % p
  | k+1, n =>
    let t := modExp a p k (n/2)
    if n%2 = 0 then t*t % p else ((t*t)%p * a)%p

theorem modExp_correct (a p k n : Nat) (h : n < 2^k) :
    modExp a p k n = a^n % p := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [modExp, this]
  | succ k ih =>
    have hn : n/2 < 2^k := by
      rw [Nat.pow_succ] at h
      omega
    rw [modExp, ih _ hn]
    have hsq : ((a^(n/2) % p) * (a^(n/2) % p)) % p = a^(n/2+n/2) % p := by
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add]
    split
    next he =>
      have hsum : n/2 + n/2 = n := by omega
      rw [hsq, hsum]
    next he =>
      have hsum : n/2 + n/2 + 1 = n := by omega
      rw [hsq, Nat.mod_mul_mod, ← Nat.pow_add_one, hsum]

end TailCertificate
