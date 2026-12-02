import Erdos307.Frame
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace Erdos307.Next61.Opposite

theorem negative_reciprocity {k δ : ℕ} (hk : k % 4 = 3) (hδ : Odd δ) :
    jacobiSym (-(k : ℤ)) δ = jacobiSym (δ : ℤ) k := by
  have h₂ : δ % 2 = 1 := Nat.odd_iff.mp hδ
  rw [jacobiSym.neg _ hδ, ZMod.χ₄_nat_eq_if_mod_four]
  by_cases h₄ : δ % 4 = 1
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega : k % 2 = 1)) h₄]
    simp [h₂, h₄]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four hk (by omega : δ % 4 = 3)]
    simp [h₂, h₄]

theorem square_obstruction {d k δ : ℕ} {x y : ℤ} (hp : k.Prime)
    (hk : k % 4 = 3) (hδ : Odd δ) (hpos : 0 < δ) (hlt : δ < k)
    (hJ : jacobiSym (d : ℤ) k = -1)
    (hx : x^2 ≡ -(k : ℤ) [ZMOD δ])
    (hy : y^2 ≡ (d : ℤ)*δ [ZMOD k]) : False := by
  have hx' := jacobiSym.mod_left' hx
  have hy' := jacobiSym.mod_left' hy
  rw [jacobiSym.pow_left, negative_reciprocity hk hδ] at hx'
  rw [jacobiSym.pow_left, jacobiSym.mul_left, hJ] at hy'
  have hc := (hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hpos h).not_gt hlt)).symm
  have hc' : (δ : ℤ).gcd k = 1 := hc
  rcases jacobiSym.eq_one_or_neg_one hc' with h | h <;> nlinarith [sq_nonneg (jacobiSym x δ), sq_nonneg (jacobiSym y k)]

private theorem odd_det {M N A B u v δ : ℕ} (hc : M.Coprime N) (he : 2 ∣ M*N)
    (hu : δ*u = M*B + N^2) (hv : δ*v = A*N+M^2) : Odd δ := by
  rw [Nat.odd_iff]
  by_contra hh
  have hδ : 2 ∣ δ := by omega
  have hb : 2 ∣ δ*u := dvd_mul_of_dvd_left hδ _
  have ha : 2 ∣ δ*v := dvd_mul_of_dvd_left hδ _
  have hbad (hm : 2 ∣ M) (hn : 2 ∣ N) : False := by
    have h := Nat.dvd_gcd hm hn
    rw [hc.gcd_eq_one] at h
    omega
  rcases Nat.prime_two.dvd_mul.mp he with hm | hn
  · have hmB : 2 ∣ M*B := dvd_mul_of_dvd_left hm _
    exact hbad hm (Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ N^2))
  · have hAN : 2 ∣ A*N := dvd_mul_of_dvd_right hn _
    exact hbad (Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ M^2)) hn

/-- A whole fixed seed is excluded for opposite tails, with no height assumption. -/
theorem no_frame {M N A B u v d k : ℕ} (hc : M.Coprime N)
    (hm : 0 < M) (hn : 0 < N) (hd : d = M*N)
    (he : 2 ∣ d) (hk : k = A*N+M*B+2*d) (hp : k.Prime)
    (hk4 : k % 4 = 3) (hj : jacobiSym (d : ℤ) k = -1)
    (h₁ : A*u+M=N*v) (h₂ : B*v+N=M*u) : False := by
  let z : ℤ := (M:ℤ)*N-(A:ℤ)*B
  have h₁' : (A:ℤ)*u+M=N*(v:ℤ) := by exact_mod_cast h₁
  have h₂' : (B:ℤ)*v+N=M*(u:ℤ) := by exact_mod_cast h₂
  obtain ⟨fu, fv⟩ := frame_solve (rfl : z = (M:ℤ)*N-(A:ℤ)*B) h₁' h₂'
  have hz : 0 < z := by
    by_contra! hz
    have hnon := mul_nonpos_of_nonpos_of_nonneg hz (Int.natCast_nonneg u)
    have hnn : 0 < (N:ℤ)^2 := by positivity
    have hmb : 0 ≤ (M:ℤ)*B := by positivity
    linarith
  let δ := z.toNat
  have hcδ : (δ:ℤ)=z := Int.toNat_of_nonneg hz.le
  have fnu : δ*u=M*B+N^2 := by exact_mod_cast hcδ.symm ▸ fu
  have fnv : δ*v=A*N+M^2 := by exact_mod_cast hcδ.symm ▸ fv
  have hodd := odd_det hc (hd ▸ he) fnu fnv
  have hpos : 0 < δ := by exact_mod_cast (hcδ.symm ▸ hz : (0:ℤ)<δ)
  have hd' : (d:ℤ)=(M:ℤ)*N := by exact_mod_cast hd
  have hk' : (k:ℤ)=(A:ℤ)*N+M*(B:ℤ)+2*d := by exact_mod_cast hk
  have hzle : z ≤ (d:ℤ) := by rw [hd']; dsimp [z]; nlinarith only [Int.mul_nonneg (Int.natCast_nonneg A) (Int.natCast_nonneg B)]
  have hdk : d < k := by nlinarith [Nat.zero_lt_of_lt (Nat.mul_pos hm hn)]
  have hlt : δ < k := lt_of_le_of_lt (by exact_mod_cast hcδ.symm ▸ hzle) hdk
  apply square_obstruction (x:=(M:ℤ)-N) (y:=(d:ℤ)+(A:ℤ)*N) hp hk4 hodd hpos hlt hj
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-((u:ℤ)+v), ?_⟩
    rw [hcδ, hk', hd']
    linear_combination fu + fv
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-((A:ℤ)*N), ?_⟩
    rw [hcδ, hk', hd']
    dsimp [z]
    ring

end Erdos307.Next61.Opposite

#print axioms Erdos307.Next61.Opposite.square_obstruction
#print axioms Erdos307.Next61.Opposite.no_frame
