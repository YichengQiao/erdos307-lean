import Frame5.DoubleHalf
import Frame5.HalfNecessary
namespace Erdos307.DoubleHalf
open Finset

theorem prime_tables_iff {A B : Finset ℕ} {q m y : ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime) (hab : Disjoint A B)
    (hq : q.Prime) (hy : y.Prime) (hq2 : 2≠q) (hy2 : 2≠y) (hneq : q≠y)
    (oq : Odd q) (om : Odd m)
    (eu : dprod A+2=(q+2)*m) (ev : dprod B=(q+2)*m+2) (ey : y+2=(q+2)*m^2) :
    (∑ p ∈ ({2,q,y}:Finset ℕ), (p:ℚ)⁻¹) * (∑ p ∈ A ∪ B, (p:ℚ)⁻¹)=1 ↔
      (csum A+q=q*m ∧ csum B=q*(m+1)) ∨
      (csum A+q+2=(2*q+2)*m ∧ csum B+2+2*m=q) := by
  refine ⟨?_,prime_tables hA hB hab hq hy hq2 hy2 hneq eu ev ey⟩
  intro h
  have hp : ∀ p ∈ ({2,q,y}:Finset ℕ), p.Prime := by
    intro p hp; simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact Nat.prime_two
    · exact hq
    · exact hy
  have ht : ∀ p ∈ A∪B, p.Prime := fun p h => (mem_union.mp h).elim (hA p) (hB p)
  rw [recipSum_eq _ hp,recipSum_eq _ ht] at h
  have hn := (solution_structure (rigidity_coprime _ hp) (rigidity_coprime _ ht)
      (dprod_pos hp).ne' (dprod_pos ht).ne' h).2
  have hd : dprod ({2,q,y}:Finset ℕ)=2*q*y := by
    unfold dprod
    rw [prod_insert (by simp [hq2,hy2] : 2 ∉ ({q,y}:Finset ℕ)),
        prod_insert (by simp [hneq] : q ∉ ({y}:Finset ℕ)),prod_singleton]
    ring
  rw [csum_union_eq hab,hd] at hn
  have hcross : csum A*dprod B+csum B*dprod A=2*q*y := by simpa [mul_comm] using hn
  have hu' : (dprod A:ℤ)+2=(q+2:ℤ)*m := by exact_mod_cast eu
  have hv' : (dprod B:ℤ)=(q+2:ℤ)*m+2 := by exact_mod_cast ev
  have hy' : (y:ℤ)+2=(q+2:ℤ)*(m:ℤ)^2 := by exact_mod_cast ey
  obtain ⟨r,hr⟩ := oq
  obtain ⟨s,hs⟩ := om
  have qr : (q:ℤ)=2*(r:ℤ)+1 := by exact_mod_cast hr
  have ms : (m:ℤ)=2*(s:ℤ)+1 := by exact_mod_cast hs
  have oda : Odd (dprod A:ℤ) := by
    refine ⟨2*(r:ℤ)*s+r+3*s,?_⟩
    rw [qr,ms] at hu'; linarith only [hu']
  have he := classify (a:=(csum A:ℤ)) (b:=(csum B:ℤ))
    (q:=(q:ℤ)) (m:=(m:ℤ)) (y:=(y:ℤ)) (u:=(dprod A:ℤ)) (v:=(dprod B:ℤ))
    (by exact_mod_cast hq.pos) (by omega) (by positivity) (by positivity)
    (by exact_mod_cast dprod_pos hA) ⟨(r:ℤ),qr⟩ oda
    (by linarith only [hu']) hv' (by linarith only [hy']) (by exact_mod_cast hcross)
  have encoded : ((csum A:ℤ)+q=(q:ℤ)*m ∧ (csum B:ℤ)=(q:ℤ)*(m+1)) ∨
      ((csum A:ℤ)+q+2=(2*(q:ℤ)+2)*m ∧ (csum B:ℤ)+2+2*m=(q:ℤ)) := by
    rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨by linarith only [h₁],h₂⟩
    · exact Or.inr ⟨by linarith only [h₁],by linarith only [h₂]⟩
  exact_mod_cast encoded

end Erdos307.DoubleHalf
#print axioms Erdos307.DoubleHalf.prime_tables_iff

