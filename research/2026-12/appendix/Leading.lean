import Erdos307.Sixty
import Erdos307.PairForm
namespace Erdos307.Paired
open Finset

theorem leading_ne {A B : Finset ℕ} (hab : Disjoint A B)
    (hp : ∀ p ∈ A ∪ B, p.Prime) :
    2*(dprod A:ℤ)*dprod B-(dprod A:ℤ)*csum B-(dprod B:ℤ)*csum A ≠ 0 := by
  intro hz
  let S := A ∪ B
  have heq : csum S = 2*dprod S := by
    change csum (A∪B)=2*dprod (A∪B)
    rw [csum_union_eq hab, dprod_union_disjoint hab]
    exact_mod_cast (show (dprod B:ℤ)*csum A+(dprod A:ℤ)*csum B =
        2*((dprod A:ℤ)*dprod B) by linarith only [hz])
  have hc := rigidity_coprime S hp
  rw [heq] at hc
  have hd : dprod S=1 := by simpa [Nat.Coprime] using hc
  by_cases hs : S=∅
  · simp [hs,csum,dprod] at heq
  · obtain ⟨p,hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hdiv : p ∣ dprod S := Finset.dvd_prod_of_mem _ hpS
    rw [hd] at hdiv
    exact (hp p hpS).not_dvd_one hdiv

theorem roots_repeat {a b c x y z : ℤ} (ha : a≠0)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    x=y ∨ x=z ∨ y=z := by
  by_cases hxy : x=y
  · exact Or.inl hxy
  by_cases hxz : x=z
  · exact Or.inr (Or.inl hxz)
  have e1 : (x-y)*(a*(x+y)+b)=0 := by linear_combination hx-hy
  have e2 : (x-z)*(a*(x+z)+b)=0 := by linear_combination hx-hz
  have h1 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hxy)
  have h2 := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hxz)
  have h3 : a*(y-z)=0 := by linear_combination h1-h2
  exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left ha)))

theorem affine_cross_roots {i j k l s t u v x y z : ℤ} (hlead : i*k-s*u≠0)
    (h : ∀ n ∈ ([x,y,z] : List ℤ), (i*n+j)*(k*n+l)=(s*n+t)*(u*n+v)) :
    x=y ∨ x=z ∨ y=z := by
  have root {n : ℤ} (hn : n ∈ ([x,y,z] : List ℤ)) :
      (i*k-s*u)*n^2+(i*l+j*k-s*v-t*u)*n+(j*l-t*v)=0 := by
    linear_combination h n hn
  exact roots_repeat hlead (root (by simp)) (root (by simp)) (root (by simp))
end Erdos307.Paired
#print axioms Erdos307.Paired.leading_ne
#print axioms Erdos307.Paired.affine_cross_roots
