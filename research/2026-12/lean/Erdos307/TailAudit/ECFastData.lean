module

public import Erdos307.TailAudit.ECModuleChecks

@[expose] public section

namespace TailCertificate.ECFastData
open TailCertificate.ModuleChecks

/-- Each modular equation has nonnegative expressions on both sides. -/
def step (n a : Nat) (B P : EC.XY) (w : EC.Step) : Bool :=
  let dp := if w.tangent then 2*P.2 else B.1
  let dm := if w.tangent then 0 else P.1
  let np := if w.tangent then 3*P.1^2+a else B.2
  let nm := if w.tangent then 0 else P.2
  let u := if w.tangent then P.1 else B.1
  (w.invDen*dp)%n == (1+w.invDen*dm)%n &&
  (w.slope*dp+nm)%n == (np+w.slope*dm)%n &&
  (w.out.1+P.1+u)%n == (w.slope^2)%n &&
  (w.out.2+P.2+w.slope*w.out.1)%n == (w.slope*P.1)%n

theorem step_sound {n a : Nat} {B P : EC.XY} {w : EC.Step}
    (h : step n a B P w = true) : EC.good (ZMod n) a B P w := by
  cases ht : w.tangent <;>
    simp only [step,ht,Bool.false_eq_true,if_false,if_true,Bool.and_eq_true,beq_iff_eq] at h
  all_goals
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
    have a₁ := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr h₁
    have a₂ := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr h₂
    have a₃ := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr h₃
    have a₄ := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr h₄
    push_cast at a₁ a₂ a₃ a₄
    simp only [EC.good,EC.den,EC.num,ht,Bool.false_eq_true,if_false,if_true]
    exact ⟨by linear_combination a₁,by linear_combination a₂,by linear_combination a₃,
      by linear_combination a₄⟩

def check (n a : Nat) (B P : EC.XY) : List EC.Step → Bool
  | [] => true
  | w::ws => step n a B P w && check n a B w.out ws

theorem check_sound {n a : Nat} {B P : EC.XY} {ws : List EC.Step}
    (h : check n a B P ws = true) : EC.check (ZMod n) a B P ws = true := by
  induction ws generalizing P with
  | nil => rfl
  | cons w ws ih =>
    simp only [check,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (step_sound h.1), ih h.2⟩

#print axioms check_sound
end TailCertificate.ECFastData
