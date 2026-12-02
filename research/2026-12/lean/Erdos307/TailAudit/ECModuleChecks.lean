module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.ReduceModChar
public import Std

@[expose] public section

-- Generic proof from Pratt.lean.
/-!
# Pratt certificates

`lucas_primality` certifies `p` prime from a witness `a` of order `p - 1`. To use it on a concrete
number one needs every prime factor of `p - 1`; `pratt` takes them as an explicit list with
multiplicity whose product is `p - 1`, so the "every prime divisor" quantifier reduces to list
membership. The two power conditions stay in `ZMod p`, where `reduce_mod_char` evaluates them by
binary exponentiation without forming `a ^ (p - 1)`: `norm_num`'s `Nat.mod` extension does not
yet do this, which is why the conditions are not stated on `ℕ`.

Paper: used by Proposition `prop:ppninherit`.
-/

namespace TailCertificate.ModuleChecks

theorem pratt (p a : ℕ) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime) (hprod : L.prod = p - 1)
    (hpow : (a : ZMod p) ^ (p - 1) = 1) (hdiv : ∀ q ∈ L, (a : ZMod p) ^ ((p - 1) / q) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) hpow ?_
  intro q hq hqd
  apply hdiv q
  rw [← hprod] at hqd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hL r hr)).mp hqr]

end TailCertificate.ModuleChecks

-- Generic proof from ModExp.lean.
namespace TailCertificate.ModuleChecks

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

end TailCertificate.ModuleChecks

-- Generic proof from FastPratt.lean.
namespace TailCertificate.ModuleChecks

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
  apply TailCertificate.ModuleChecks.pratt p a L hL hprod
  · exact (pow_one_iff p a k (p-1) hb).2 (of_decide_eq_true h)
  · intro q hq heq
    have hk := Nat.lt_of_le_of_lt (Nat.div_le_self (p-1) q) hb
    exact (of_decide_eq_true (List.all_eq_true.mp hs q hq)) ((pow_one_iff p a k _ hk).1 heq)

end TailCertificate.ModuleChecks

-- Generic proof from PartialOrder.lean.
namespace TailCertificate.ModuleChecks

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

end TailCertificate.ModuleChecks

-- Generic proof from BLS.lean.
namespace TailCertificate.ModuleChecks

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

end TailCertificate.ModuleChecks

-- Generic proof from ECBound.lean.
namespace TailCertificate.ModuleChecks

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

end TailCertificate.ModuleChecks

-- Generic proof from ECPrime.lean.
namespace TailCertificate.ModuleChecks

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

end TailCertificate.ModuleChecks

-- Generic proof from ECTrace.lean.
namespace TailCertificate.ModuleChecks.EC

/-- Affine coordinates, with canonical natural representatives in certificates. -/
abbrev XY := Nat × Nat

/-- A chord or a tangent, with slope and inverse denominator computed by the prover. -/
structure Step where
  tangent : Bool
  slope : Nat
  invDen : Nat
  out : XY
  deriving Repr

def den (R : Type*) [CommRing R] (t : Bool) (B P : XY) : R :=
  if t then 2 * P.2 else (B.1 : R) - P.1

def num (R : Type*) [CommRing R] (a : Nat) (t : Bool) (B P : XY) : R :=
  if t then 3*(P.1:R)^2+a else (B.2 : R) - P.2

def good (R : Type*) [CommRing R] (a : Nat) (B P : XY) (w : Step) : Prop :=
  den R w.tangent B P * w.invDen = 1 ∧
  (w.slope:R) * den R w.tangent B P = num R a w.tangent B P ∧
  (w.out.1:R) = (w.slope:R)^2 - P.1 - (if w.tangent then P.1 else B.1) ∧
  (w.out.2:R) = w.slope * ((P.1:R) - w.out.1) - P.2

instance (R : Type*) [CommRing R] [DecidableEq R] (a : Nat) (B P : XY) (w : Step) :
    Decidable (good R a B P w) := by unfold good; infer_instance

theorem good_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a : Nat} {B P : XY} {w : Step} (h : good R a B P w) : good S a B P w := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  have a₁ := congrArg f h₁
  have a₂ := congrArg f h₂
  have a₃ := congrArg f h₃
  have a₄ := congrArg f h₄
  cases ht : w.tangent <;> simp [good, den, num, ht,map_ofNat] at a₁ a₂ a₃ a₄ ⊢ <;> exact ⟨a₁,a₂,a₃,a₄⟩

section Field

variable {F : Type*} [Field F] [DecidableEq F] {a b : Nat}

abbrev W (F : Type*) [Field F] (a b : Nat) := shortCurve (a:F) (b:F)
abbrev smooth (F : Type*) [Field F] (a b : Nat) (P : XY) := (W F a b).Nonsingular P.1 P.2

abbrev pt {P : XY} (h : smooth F a b P) : (W F a b).Point :=
  WeierstrassCurve.Affine.Point.some _ _ h

def coords {A B : F} : (shortCurve A B).Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x,y)

omit [DecidableEq F] in
theorem from_coords {C : (W F a b).Point} {P : XY}
    (h : coords C = some ((P.1:F),(P.2:F))) : ∃ hs : smooth F a b P, C = pt hs := by
  cases C with
  | zero => cases h
  | some x y hs =>
    obtain ⟨hx,hy⟩ : x=(P.1:F) ∧ y=(P.2:F) := by simpa [coords] using h
    subst x; subst y
    exact ⟨hs,rfl⟩

theorem step_sum {B P : XY} {w : Step}
    (hb : smooth F a b B) (hp : smooth F a b P) (h : good F a B P w) :
    ∃ ho : smooth F a b w.out, pt ho = pt hp + (if w.tangent then pt hp else pt hb) := by
  obtain ⟨hu,hs,hx,hy⟩ := h
  have hden : den F w.tangent B P ≠ 0 := left_ne_zero_of_mul_eq_one hu
  suffices hc : coords (pt hp + (if w.tangent then pt hp else pt hb))
      = some ((w.out.1:F),(w.out.2:F)) by
    obtain ⟨ho,he⟩ := from_coords hc
    exact ⟨ho,he.symm⟩
  cases ht : w.tangent with
  | false =>
    have hdx : (P.1:F) ≠ B.1 := by simpa [den,ht,sub_ne_zero,ne_comm] using hden
    have sl : (W F a b).slope P.1 B.1 P.2 B.2 = w.slope := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hdx, div_eq_iff (sub_ne_zero.mpr hdx)]
      simp [den,num,ht] at hs
      linear_combination hs
    simp only [ht,Bool.false_eq_true,if_false] at hx ⊢
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hdx]
    simp only [coords,Option.some.injEq,Prod.mk.injEq]
    rw [sl]
    simp [W, shortCurve, WeierstrassCurve.Affine.negY] 
    exact ⟨by linear_combination -hx, by rw [hx] at hy; linear_combination -hy⟩
  | true =>
    have hn : (P.2:F) ≠ (W F a b).negY P.1 P.2 := by
      simp [W,shortCurve,WeierstrassCurve.Affine.negY]
      intro hz
      apply hden
      simp only [den,ht,if_true]
      linear_combination hz
    have sl : (W F a b).slope P.1 P.1 P.2 P.2 = w.slope := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hn, div_eq_iff (sub_ne_zero.mpr hn)]
      simp [W,shortCurve,WeierstrassCurve.Affine.negY,den,num,ht] at hs ⊢
      linear_combination -hs
    simp only [ht,if_true] at hx ⊢
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hn]
    simp only [coords,Option.some.injEq,Prod.mk.injEq]
    rw [sl]
    simp [W,shortCurve,WeierstrassCurve.Affine.negY]
    exact ⟨by linear_combination -hx, by rw [hx] at hy; linear_combination -hy⟩

def endPt (P : XY) : List Step → XY
  | [] => P
  | w::ws => endPt w.out ws

def endScalar (k : Nat) : List Step → Nat
  | [] => k
  | w::ws => endScalar (if w.tangent then k+k else k+1) ws

def check (R : Type*) [CommRing R] [DecidableEq R] (a : Nat) (B P : XY) : List Step → Bool
  | [] => true
  | w::ws => decide (good R a B P w) && check R a B w.out ws

theorem check_map {R S : Type*} [CommRing R] [CommRing S] [DecidableEq R] [DecidableEq S]
    (f : R →+* S) {a : Nat} {B P : XY} {ws : List Step}
    (h : check R a B P ws = true) : check S a B P ws = true := by
  induction ws generalizing P with
  | nil => rfl
  | cons w ws ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨good_map f h.1,ih h.2⟩

theorem walk {B P : XY} {ws : List Step} {k : Nat} (hb : smooth F a b B)
    (hp : smooth F a b P) (hk : pt hp = k • pt hb)
    (h : check F a B P ws = true) :
    ∃ ho : smooth F a b (endPt P ws), pt ho = endScalar k ws • pt hb := by
  induction ws generalizing k P with
  | nil => exact ⟨hp,hk⟩
  | cons w ws ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ho,he⟩ := step_sum hb hp h.1
    apply ih ho _ h.2
    rw [he,hk]
    cases ht : w.tangent <;> simp [add_nsmul]

end Field

theorem sqrtBound (n q s : Nat) (hn : n < (s+1)^2) (hq : 2*s+1 < q) :
    2*Nat.sqrt n+1 < q := by
  have : Nat.sqrt n < s+1 := Nat.sqrt_lt'.2 hn
  omega

/-- Check the entire multiplication in ZMod n, then reduce along every ZMod n → ZMod r.
The supplied multiplier is q-1, and the final operation closes with the negative of the start. -/
theorem certified (n q a b : Nat) (B : XY) (invY : Nat) (ws : List Step)
    (hn : 1 < n) (hq : q.Prime) (hbound : 2*Nat.sqrt n+1 < q)
    (hm : endScalar 1 ws + 1 = q)
    (heq : (B.2:ZMod n)^2 = (B.1:ZMod n)^3+a*B.1+b)
    (hu : (2:ZMod n)*B.2*invY = 1)
    (hw : check (ZMod n) a B B ws = true)
    (hx : ((endPt B ws).1:ZMod n) = B.1)
    (hy : ((endPt B ws).2:ZMod n) = -(B.2:ZMod n)) : n.Prime := by
  apply prime_of_ec_point n q hn hq hbound
  intro r hr hd
  letI : Fact r.Prime := ⟨hr⟩
  let f := ZMod.castHom hd (ZMod r)
  have hu' : (2:ZMod r)*B.2*invY=1 := by simpa [map_ofNat] using congrArg f hu
  have hne : (2:ZMod r)*B.2 ≠ 0 := left_ne_zero_of_mul_eq_one hu'
  have hb : smooth (ZMod r) a b B := by
    apply ((W (ZMod r) a b).nonsingular_iff _ _).2
    constructor
    · apply ((W (ZMod r) a b).equation_iff _ _).2
      simpa [W,shortCurve] using congrArg f heq
    · right
      simp [W,shortCurve]
      intro h
      apply hne
      linear_combination h
  obtain ⟨ho,hmul⟩ := walk (k:=1) hb hb (by simp) (check_map f hw)
  refine ⟨a,b,pt hb,WeierstrassCurve.Affine.Point.some_ne_zero _,?_⟩
  rw [← hm,add_nsmul,one_nsmul,←hmul]
  apply WeierstrassCurve.Affine.Point.add_of_Y_eq
  · simpa using congrArg f hx
  · simpa [W,shortCurve,WeierstrassCurve.Affine.negY] using congrArg f hy

end TailCertificate.ModuleChecks.EC
