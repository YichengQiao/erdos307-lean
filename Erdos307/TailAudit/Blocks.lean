import Erdos307.TailAudit.Grid

namespace TailCertificate

def allowed (z : Nat) (table : Nat × Nat) : Bool := table.2.testBit (z % table.1)

/-- Each bit table admits the square of every residue; allowing extra bits is safe. -/
def coversSquares (table : Nat × Nat) : Bool :=
  decide (0 < table.1) &&
  (List.range table.1).all (fun v => allowed (v*v) table)

theorem square_allowed {table : Nat × Nat} (hc : coversSquares table = true) (x : Nat) :
    allowed (x*x) table = true := by
  obtain ⟨hpos,hall⟩ := Bool.and_eq_true_iff.mp hc
  have hv := List.all_eq_true.mp hall (x % table.1)
    (List.mem_range.mpr (Nat.mod_lt _ (of_decide_eq_true hpos)))
  simpa only [allowed, ← Nat.mul_mod] using hv

def tables : List (Nat × Nat) := [(64,144680414395695635),(63,288872697407275667),
  (65,20863489977805260307),(11,571),(17,107287),(19,199411),(23,340831),
  (29,332473075),(31,303908791),(37,96068509339),(41,1870503675703),
  (43,3678700564051),(47,4626135339999)]

theorem tables_sound : tables.all coversSquares = true := by decide

def stepOK (a b d cap m r k : Nat) : Bool :=
  let v := k*m+r
  let q := (v*v-d)/a
  let z := b*q+d
  decide (cap ≤ v ∨ v*v ≠ a*q+d) || !(tables.all (allowed z)) || nonsquare z

theorem step_sound {a b d cap m r k q y : Nat} (ha : 0<a)
    (hcap : k*m+r < cap) (he : (k*m+r)*(k*m+r) = a*q+d)
    (hc : stepOK a b d cap m r k = true) (ht : tables.all coversSquares = true) :
    y*y ≠ b*q+d := by
  intro hsq
  have hq : ((k*m+r)*(k*m+r)-d)/a = q := by rw [he, Nat.add_sub_cancel, Nat.mul_div_cancel_left q ha]
  have htable : tables.all (allowed (b*q+d)) = true := by
    apply List.all_eq_true.mpr
    intro t ht'
    rw [← hsq]
    exact square_allowed (List.all_eq_true.mp ht t ht') _
  unfold stepOK at hc
  dsimp only at hc
  rw [hq] at hc
  simp [he, Nat.not_le.mpr hcap, htable] at hc
  exact nonsquare_sound hc y hsq

def block (a b d cap m r start len : Nat) : Bool :=
  (List.range len).all fun i => stepOK a b d cap m r (start+i)

theorem block_at {a b d cap m r width count k : Nat}
    (hwidth : 0 < width) (hk : k < width*count)
    (hc : ∀ j < count, block a b d cap m r (j*width) width = true) :
    stepOK a b d cap m r k = true := by
  have hj : k/width < count := (Nat.div_lt_iff_lt_mul hwidth).mpr (by simpa [Nat.mul_comm] using hk)
  have h := List.all_eq_true.mp (hc (k/width) hj) (k%width) (List.mem_range.mpr (Nat.mod_lt _ hwidth))
  have he : k/width*width + k%width = k := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  exact he ▸ h

theorem blocks_grid {a b d cap m width count q x y : Nat} {rs : List Nat}
    (ha : 0<a) (hm : 0<m) (hw : 0<width) (hcover : cap ≤ (width*count)*m)
    (ht : tables.all coversSquares = true)
    (hb : ∀ r ∈ rs, ∀ j < count, block a b d cap m r (j*width) width = true)
    (hx : x<cap) (hr : x%m ∈ rs) (he : x*x = a*q+d) : y*y ≠ b*q+d := by
  have hk := (Nat.div_lt_iff_lt_mul hm).mpr (Nat.lt_of_lt_of_le hx hcover)
  have hc := block_at hw hk (hb _ hr)
  have hv : x/m*m+x%m = x := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  exact step_sound ha (by simpa only [hv] using hx) (by simpa only [hv] using he) hc ht

end TailCertificate
