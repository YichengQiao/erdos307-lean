import Erdos307.TailAudit.FastPratt

namespace TailCertificate

/-- A large known order modulo every prime divisor determines primality.
The witness `a` can be obtained by raising a generator to the unknown cofactor
of the certified part `F` of `n-1`. -/
theorem prime_of_large_order (n F : ℕ) (a : ZMod n) (hn : 1 < n) (hf : 0 < F)
    (hlarge : n < F^2) (hpow : a^F = 1)
    (hu : ∀ q : ℕ, q.Prime → q ∣ F → IsUnit (a^(F/q)-1)) : n.Prime := by
  by_contra h
  let l := n.minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  letI : Fact l.Prime := ⟨hl⟩
  let f := ZMod.castHom (Nat.minFac_dvd n) (ZMod l)
  have horder : orderOf (f a) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hf
    · rw [← map_pow, hpow, map_one]
    · intro q hq hd he
      have hh := ((hu q hq hd).map f).ne_zero
      rw [map_sub, map_pow, map_one, he, sub_self] at hh
      exact hh rfl
  have hFl : F ≤ l := by
    calc
      F = orderOf (f a) := horder.symm
      _ ≤ Fintype.card (ZMod l) := orderOf_le_card_univ
      _ = l := ZMod.card l
  have : F^2 ≤ n := (Nat.pow_le_pow_left hFl 2).trans (Nat.minFac_sq_le_self (by omega) h)
  omega

/-- Partial-factorization (Pocklington) checker using a single witness of
large order and one coprimality computation per known prime factor. -/
def partialOK (n a F k : ℕ) (L : List ℕ) : Bool :=
  decide (modExp a n k F = 1%n) &&
    L.all fun q => decide ((modExp a n k (F/q) + n - 1).Coprime n)

theorem partialOrder (n a F k : ℕ) (L : List ℕ) (hn : 1 < n) (hf : 0 < F)
    (hlarge : n < F^2) (hb : F < 2^k) (hL : ∀ q ∈ L, q.Prime) (hprod : L.prod = F)
    (hok : partialOK n a F k L = true) : n.Prime := by
  obtain ⟨hh, hs⟩ := Bool.and_eq_true_iff.mp hok
  apply prime_of_large_order n F (a : ZMod n) hn hf hlarge
  · exact (pow_one_iff n a k F hb).2 (of_decide_eq_true hh)
  · intro q hq hqd
    have hm : q ∈ L := by
      rw [← hprod] at hqd
      obtain ⟨v,hv,hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hL v hv)).mp hqv]
    let r := modExp a n k (F/q)
    have hc : (r+n-1).Coprime n := of_decide_eq_true (List.all_eq_true.mp hs q hm)
    have hcast : (r : ZMod n) = (a : ZMod n)^(F/q) := by
      dsimp [r]
      rw [modExp_correct _ _ _ _ ((Nat.div_le_self F q).trans_lt hb),
        ZMod.natCast_mod, Nat.cast_pow]
    have hunit := (ZMod.isUnit_iff_coprime (r+n-1) n).2 hc
    rwa [Nat.cast_sub (by omega : 1 ≤ r+n), Nat.cast_add, ZMod.natCast_self,
      add_zero, Nat.cast_one, hcast] at hunit

end TailCertificate
