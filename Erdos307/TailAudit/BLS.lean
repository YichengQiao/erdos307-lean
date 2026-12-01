import Erdos307.TailAudit.PartialOrder
import Mathlib.FieldTheory.Finite.Basic

namespace TailCertificate

/-- In the classical BLS cube-root test, a composite would factor into
two numbers congruent to one modulo F and would give a square discriminant. -/
theorem bls_arithmetic {n F H G l r : ℕ} (hF : 1 < F) (hH : H < F)
    (hsize : n < F^3) (hdigits : n = 1+F*(H+F*G)) (hfactor : n = l*r)
    (hl : 1 < l) (hr : 1 < r) (hlF : F ∣ l-1) :
    ∃ w : ℕ, H^2 = 4*G+w^2 := by
  obtain ⟨i, hi⟩ := hlF
  have hlval : l = 1 + F*i := by omega
  have hcong : 1 ≡ n [MOD F] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).2
    ⟨H+F*G, by omega⟩
  have hlcong : 1 ≡ l [MOD F] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ l)).2 ⟨i,hi⟩
  have hrcong : 1 ≡ r [MOD F] := calc
    1 ≡ n [MOD F] := hcong
    _ = l*r := hfactor
    _ ≡ 1*r [MOD F] := hlcong.symm.mul_right r
    _ = r := Nat.one_mul r
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mp hrcong
  have hrval : r = 1 + F*j := by omega
  have hi0 : 0 < i := by by_contra! h; simp_all
  have hj0 : 0 < j := by by_contra! h; simp_all
  have hexp : 1 + F*((i+j)+F*(i*j)) = n := by rw [hfactor,hlval,hrval]; ring
  have hc : H+F*G = (i+j)+F*(i*j) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < F)
    omega
  have hij : i+j ≤ i*j+1 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
    rw [hu,hv]; nlinarith
  have hsum : i+j < F := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left F h
    have h2 := Nat.mul_le_mul_left (F*F) (h.trans hij)
    nlinarith only [h1,h2,hexp,hsize]
  have hh : H = i+j := by
    have hw := congrArg (· % F) hc
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hH, Nat.mod_eq_of_lt hsum] using hw
  have hg : G = i*j := by apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < F); omega
  rw [hh,hg]
  rcases le_total i j with h|h
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨w, by ring⟩
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨w, by ring⟩

theorem prime_of_bls_order (n F H G : ℕ) (a : ZMod n)
    (hn : 1 < n) (hF : 1 < F) (hH : H < F)
    (hsize : n < F^3) (hdigits : n = 1+F*(H+F*G))
    (hnonsq : ¬∃ w : ℕ, H^2 = 4*G+w^2)
    (hpow : a^F = 1) (hu : ∀ q : ℕ, q.Prime → q ∣ F → IsUnit (a^(F/q)-1)) :
    n.Prime := by
  by_contra h
  let l := n.minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  letI : Fact l.Prime := ⟨hl⟩
  let f := ZMod.castHom (Nat.minFac_dvd n) (ZMod l)
  have hf : (f a)^F = 1 := by rw [← map_pow, hpow, map_one]
  have horder : orderOf (f a) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) hf
    intro q hq hd he
    have hh := ((hu q hq hd).map f).ne_zero
    rw [map_sub,map_pow,map_one,he,sub_self] at hh
    exact hh rfl
  have hne : f a ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : F ≠ 0)] at hf
    exact zero_ne_one hf
  have hdiv : F ∣ l-1 := horder ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  obtain ⟨r,hr⟩ := Nat.minFac_dvd n
  have hll : l^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
  have hl1 := hl.one_lt
  have hr1 : 1 < r := by
    change n = l*r at hr
    by_contra! h
    have hh : r=0 ∨ r=1 := by omega
    rcases hh with hz|hz
    · rw [hz,Nat.mul_zero] at hr; omega
    · rw [hz,Nat.mul_one] at hr
      have h2 := Nat.mul_le_mul_left l (show 2 ≤ l by omega)
      nlinarith only [hll,hr,h2,hl1]
  exact hnonsq (bls_arithmetic hF hH hsize hdigits hr hl1 hr1 hdiv)

def discOK (H G w : Nat) : Bool := decide (H^2 < 4*G ∨
    (4*G+w^2 < H^2 ∧ H^2 < 4*G+(w+1)^2))

theorem discOK_sound {H G w : Nat} (hok : discOK H G w = true) :
    ¬∃ z : ℕ, H^2 = 4*G+z^2 := by
  rintro ⟨z,he⟩
  rcases of_decide_eq_true hok with hl|⟨hl,hh⟩
  · omega
  · by_cases h : z ≤ w
    · have := Nat.pow_le_pow_left h 2; omega
    · have := Nat.pow_le_pow_left (show w+1 ≤ z by omega) 2; omega

theorem blsCheck (n a F H G w k : ℕ) (L : List ℕ) (hn : 1 < n) (hf : 1 < F)
    (hH : H < F) (hsize : n < F^3) (hdigits : n = 1+F*(H+F*G))
    (hdisc : discOK H G w = true) (hb : F < 2^k) (hL : ∀ q ∈ L, q.Prime)
    (hprod : L.prod = F) (hok : partialOK n a F k L = true) : n.Prime := by
  obtain ⟨hh, hs⟩ := Bool.and_eq_true_iff.mp hok
  apply prime_of_bls_order n F H G (a : ZMod n) hn hf hH hsize hdigits (discOK_sound hdisc)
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
      rw [modExp_correct _ _ _ _ ((Nat.div_le_self F q).trans_lt hb), ZMod.natCast_mod, Nat.cast_pow]
    have hunit := (ZMod.isUnit_iff_coprime (r+n-1) n).2 hc
    rwa [Nat.cast_sub (by omega : 1 ≤ r+n), Nat.cast_add, ZMod.natCast_self,
      add_zero, Nat.cast_one, hcast] at hunit

end TailCertificate
