import Std

namespace TailCertificate

/-- Produces only a proposed floor. The strict-square comparison validates it. -/
def sqrtGuess (z : Nat) : Nat :=
  let bits := z.log2 + 1
  let seed := 2 ^ ((bits+1)/2)
  let step := fun x : Nat => min x ((x + z / x) / 2)
  (List.range (bits.log2+3)).foldl (fun x _ => step x) seed

def nonsquare (z : Nat) : Bool :=
  let t := sqrtGuess z
  decide (t*t < z ∧ z < (t+1)*(t+1))

theorem nonsquare_sound {z : Nat} (hc : nonsquare z = true) (y : Nat) :
    y*y ≠ z := by
  have ⟨hl, hh⟩ := of_decide_eq_true hc
  intro hy
  by_cases h : y ≤ sqrtGuess z
  · have hm := Nat.mul_le_mul h h
    omega
  · have h' : sqrtGuess z + 1 ≤ y := by omega
    have hm := Nat.mul_le_mul h' h'
    omega

/-- If the first square fixes an integer tail, test the other square. -/
def rejectRoot (a b d v : Nat) : Bool :=
  let q := (v*v - d) / a
  decide (v*v ≠ a*q + d) || nonsquare (b*q+d)

theorem rejectRoot_sound {a b d v q y : Nat} (ha : 0 < a)
    (hx : v*v = a*q+d) (hr : rejectRoot a b d v = true) : y*y ≠ b*q+d := by
  have he : (v*v-d)/a = q := by rw [hx, Nat.add_sub_cancel, Nat.mul_div_cancel_left q ha]
  unfold rejectRoot at hr
  rw [he] at hr
  simp only [hx, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at hr
  exact nonsquare_sound hr y

/-- Cover all integers under an exclusive cap in specified residue classes. -/
def gridOK (a b d cap modulus : Nat) (roots : List Nat) : Bool :=
  roots.all fun r =>
    (List.range (cap / modulus + 1)).all fun k =>
      let v := k*modulus + r
      decide (cap ≤ v) || rejectRoot a b d v

theorem grid_sound {a b d cap modulus q v y : Nat} {roots : List Nat}
    (ha : 0 < a) (hv : v < cap) (hclass : v % modulus ∈ roots)
    (hgrid : gridOK a b d cap modulus roots = true)
    (hx : v*v = a*q+d) : y*y ≠ b*q+d := by
  have hc := List.all_eq_true.mp hgrid (v % modulus) hclass
  have hk : v / modulus ∈ List.range (cap / modulus + 1) := by
    apply List.mem_range.mpr
    by_cases hm : modulus = 0
    · simp [hm]
    · have hmpos : 0 < modulus := by omega
      apply (Nat.div_lt_iff_lt_mul hmpos).mpr
      have he := Nat.mod_add_div cap modulus
      have hr := Nat.mod_lt cap hmpos
      rw [Nat.succ_mul, Nat.mul_comm (cap / modulus)]
      omega
  have h := List.all_eq_true.mp hc (v/modulus) hk
  have he : v/modulus*modulus + v%modulus = v := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  dsimp only at h
  rw [he] at h
  simp only [Nat.not_le.mpr hv, decide_false, Bool.false_or] at h
  exact rejectRoot_sound ha hx h

/-- A modulus dividing a coefficient sees the same square target at every tail. -/
theorem square_residue {a d q v m : Nat} (hm : m ∣ a) (hv : v*v = a*q+d) :
    v*v % m = d % m := by
  rw [hv]
  obtain ⟨k,hk⟩ := hm
  rw [hk, Nat.mul_assoc, Nat.mul_add_mod_self_left]

/-- An input x < A to the plus-square equation implies q < A, including for huge q. -/
theorem tail_lt {A d x q : Nat} (hx : x < A) (he : x*x = A*q+d) : q < A := by
  apply Nat.lt_of_not_ge
  intro h
  have h1 := Nat.mul_le_mul_left A h
  have hA : 0 < A := by omega
  have h2 := Nat.mul_lt_mul_of_pos_right hx hA
  have h3 := Nat.mul_le_mul_left x (Nat.le_of_lt hx)
  omega

theorem other_lt {A B d x y q cap : Nat} (hx : x < A)
    (hs : x*x = A*q+d) (ht : y*y = B*q+d) (hc : B*A+d < cap*cap) :
    y < cap := by
  apply Nat.lt_of_not_ge
  intro h
  have h₁ := Nat.mul_le_mul_left B (Nat.le_of_lt (tail_lt hx hs))
  have h₂ := Nat.mul_le_mul h h
  omega

end TailCertificate

