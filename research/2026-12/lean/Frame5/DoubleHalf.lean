import Erdos307.Lvl60Factor
import Mathlib.Tactic
namespace Erdos307.DoubleHalf
open Finset

theorem scalar {q m y u v a b : ℚ}
    (hq : q ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (ey : y=(q+2)*m^2-2) (eu : u=(q+2)*m-2) (ev : v=(q+2)*m+2)
    (eh : (a=q*(m-1) ∧ b=q*(m+1)) ∨ (a=(2*q+2)*m-q-2 ∧ b=q-2-2*m)) :
    ((2:ℚ)⁻¹+q⁻¹+y⁻¹)*(a/u+b/v)=1 := by
  have h₁ : (q+2)*y+2*q=u*v := by rw [ey,eu,ev]; ring
  have h₂ : a*v+b*u=2*q*y := by
    rcases eh with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb,ey,eu,ev] <;> ring
  calc
    _ = (((q+2)*y+2*q)/(2*q*y))*((a*v+b*u)/(u*v)) := by
      field_simp [hq,hy,hu,hv]
    _ = 1 := by rw [h₁,h₂]; field_simp [hq,hy,hu,hv]

theorem prime_tables {A B : Finset ℕ} {q m y : ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime) (hab : Disjoint A B)
    (hq : q.Prime) (hy : y.Prime) (hq2 : 2 ≠ q) (hy2 : 2 ≠ y) (hneq : q ≠ y)
    (eu : dprod A+2=(q+2)*m) (ev : dprod B=(q+2)*m+2)
    (ey : y+2=(q+2)*m^2)
    (eh : (csum A+q=q*m ∧ csum B=q*(m+1)) ∨
      (csum A+q+2=(2*q+2)*m ∧ csum B+2+2*m=q)) :
    (∑ p ∈ ({2,q,y}:Finset ℕ), (p:ℚ)⁻¹) *
      (∑ p ∈ A ∪ B, (p:ℚ)⁻¹) = 1 := by
  have ey' : (y:ℚ)+2=(q+2:ℚ)*(m:ℚ)^2 := by exact_mod_cast ey
  have eu' : (dprod A:ℚ)+2=(q+2:ℚ)*m := by exact_mod_cast eu
  have ev' : (dprod B:ℚ)=(q+2:ℚ)*m+2 := by exact_mod_cast ev
  have ha : (dprod A:ℚ)≠0 := by exact_mod_cast (dprod_pos hA).ne'
  have hb : (dprod B:ℚ)≠0 := by exact_mod_cast (dprod_pos hB).ne'
  rw [sum_union hab, recipSum_eq A hA, recipSum_eq B hB]
  rw [sum_insert (by simp [hq2,hy2] : 2 ∉ ({q,y}:Finset ℕ)),
      sum_insert (by simp [hneq] : q ∉ ({y}:Finset ℕ)),sum_singleton]
  rw [← add_assoc]
  apply scalar (m:=(m:ℚ)) (by exact_mod_cast hq.ne_zero) (by exact_mod_cast hy.ne_zero)
    ha hb (by linarith only [ey']) (by linarith only [eu']) ev'
  rcases eh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    have h₁' : (csum A:ℚ)+q=(q:ℚ)*m := by exact_mod_cast h₁
    refine ⟨?_,by exact_mod_cast h₂⟩
    linarith only [h₁']
  · right
    have h₁' : (csum A:ℚ)+q+2=(2*(q:ℚ)+2)*m := by exact_mod_cast h₁
    have h₂' : (csum B:ℚ)+2+2*m=(q:ℚ) := by exact_mod_cast h₂
    exact ⟨by linarith only [h₁'],by linarith only [h₂']⟩

end Erdos307.DoubleHalf
#print axioms Erdos307.DoubleHalf.prime_tables
