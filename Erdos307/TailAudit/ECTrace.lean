import Erdos307.TailAudit.ECPrime

namespace TailCertificate.EC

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

end TailCertificate.EC
