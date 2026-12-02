import Mathlib.Tactic
namespace Erdos307.DoubleHalf

theorem classify {q m u v y a b : ℤ}
    (hq : 0<q) (hm : 1≤m) (ha : 0≤a) (hb : 0≤b) (hU : 0<u)
    (oq : Odd q) (ou : Odd u)
    (hu : u=(q+2)*m-2) (hv : v=(q+2)*m+2) (hy : y=(q+2)*m^2-2)
    (cross : a*v+b*u=2*q*y) :
    (a=q*(m-1) ∧ b=q*(m+1)) ∨ (a=(2*q+2)*m-q-2 ∧ b=q-2-2*m) := by
  have diff : v-u=4 := by linarith only [hu,hv]
  have square : (q+2)*y+2*q=u*v := by rw [hy,hu,hv]; ring
  obtain ⟨r,hr⟩ := ou
  let j := r*(r+1)
  have bez : u*(u+j)-v*j=1 := by
    have ev : v=u+4 := by linarith only [diff]
    rw [ev,hr]; dsimp [j]; ring
  let M := (q+2)*a+q^2
  let N := (q+2)*b-q^2
  have bal : M*v+N*u=2*q*(u*v) := by
    calc
      _ = (q+2)*(a*v+b*u)+q^2*(v-u) := by dsimp [M,N]; ring
      _ = _ := by rw [cross,diff,← square]; ring
  let c := 2*q*v-N
  have hC : M*v=u*c := by dsimp [c]; linear_combination bal
  let k := (u+j)*M-j*c
  have ku : k*u=M := by
    calc
      _ = (u*(u+j)-v*j)*M := by dsimp [k]; linear_combination j*hC
      _ = _ := by rw [bez,one_mul]
  have lv : (2*q-k)*v=N := by
    apply mul_left_cancel₀ (ne_of_gt hU)
    linear_combination -bal-v*ku
  have hkprod : 0<k*u := by rw [ku]; dsimp [M]; positivity
  have hk : 0<k := pos_of_mul_pos_left hkprod hU.le
  have vq : q<v := by
    have hm' := mul_le_mul_of_nonneg_left hm (show 0≤q+2 by omega)
    linarith only [hm',hv]
  have hneg : -q*v<N := by
    dsimp [N]
    nlinarith only [mul_pos hq (sub_pos.mpr vq),mul_nonneg (show 0≤q+2 by omega) hb]
  have hk3 : k<3*q := by
    by_contra! hl
    have hp := mul_le_mul_of_nonneg_right (show 2*q-k≤ -q by omega) (show 0≤v by omega)
    linarith only [lv,hneg,hp]
  obtain ⟨w,hw⟩ := oq
  let z := (k-q)-(w+1)*(k*m-a-q)
  have twice : 2*(k-q)=(q+2)*(k*m-a-q) := by
    dsimp [M] at ku
    linear_combination -ku+k*hu
  have kz : k=q+(q+2)*z := by
    dsimp [z]
    linear_combination -(k-q)*hw-(w+1)*twice
  have hz0 : 0≤z := by
    by_contra! hz
    have hz' := mul_le_mul_of_nonneg_left (show z≤ -1 by omega) (show 0≤q+2 by omega)
    nlinarith only [kz,hk,hz']
  have hz1 : z≤1 := by
    by_contra! hz
    have hz' := mul_le_mul_of_nonneg_left (show 2≤z by omega) (show 0≤q+2 by omega)
    nlinarith only [kz,hk3,hz']
  have solveA {aa : ℤ} (h : (q+2)*a=(q+2)*aa) : a=aa :=
    mul_left_cancel₀ (by omega : q+2≠0) h
  have solveB {bb : ℤ} (h : (q+2)*b=(q+2)*bb) : b=bb :=
    mul_left_cancel₀ (by omega : q+2≠0) h
  dsimp [M] at ku
  dsimp [N] at lv
  rcases (show z=0 ∨ z=1 by omega) with h | h
  · have e : k=q := by simpa [h] using kz
    rw [e,hu] at ku; rw [e,hv] at lv
    exact Or.inl ⟨solveA (by linear_combination -ku),solveB (by linear_combination -lv)⟩
  · have e : k=2*q+2 := by rw [h] at kz; linarith only [kz]
    rw [e,hu] at ku; rw [e,hv] at lv
    exact Or.inr ⟨solveA (by linear_combination -ku),solveB (by linear_combination -lv)⟩

end Erdos307.DoubleHalf
#print axioms Erdos307.DoubleHalf.classify


