import Erdos307.FactorExtra.All

namespace NewFactor.Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private def apart : Nat → List Nat → List Nat → Bool
  | _, [], _ | _, _, [] => true
  | 0, _ :: _, _ :: _ => false
  | n+1, a::as, b::bs => if a < b then apart n as (b::bs)
      else if b < a then apart n (a::as) bs else false

private theorem apart_sound {n : Nat} {xs ys : List Nat}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) (h : apart n xs ys = true)
    (z : Nat) (hz : z ∈ xs) : z ∉ ys := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [apart]
  | succ n ih =>
    cases xs with
    | nil => simp at hz
    | cons a as =>
      cases ys with
      | nil => simp
      | cons b bs =>
        by_cases hlt : a < b
        · simp only [apart, if_pos hlt] at h
          rcases List.mem_cons.mp hz with rfl | hm
          · rintro hz
            rcases List.mem_cons.mp hz with he | hm
            · omega
            · have := (List.pairwise_cons.mp hy).1 _ hm
              omega
          · exact ih (List.pairwise_cons.mp hx).2 hy h hm
        · by_cases hgt : b < a
          · simp only [apart, if_neg hlt, if_pos hgt] at h
            intro hz'
            rcases List.mem_cons.mp hz' with rfl | hm
            · rcases List.mem_cons.mp hz with he | hn
              · omega
              · have := (List.pairwise_cons.mp hx).1 _ hn
                omega
            · exact ih hx (List.pairwise_cons.mp hy).2 h hz hm
          · simp [apart,hlt,hgt] at h

private def poolCodes (rs : List Row) := rs.map (fun r => code r.pool)

private theorem sorted_new : (poolCodes rows).Pairwise (· < ·) := by
  apply List.isChain_iff_pairwise.mp
  decide

private theorem sorted_old : (poolCodes NewFactor.rows).Pairwise (· < ·) := by
  apply List.isChain_iff_pairwise.mp
  decide

private theorem compared : apart 3699 (poolCodes rows) (poolCodes NewFactor.rows) = true := by decide

theorem disjoint_pools {r s : Row} (hr : r ∈ rows) (hs : s ∈ NewFactor.rows) : r.pool ≠ s.pool := by
  intro he
  apply apart_sound sorted_new sorted_old compared (code r.pool) (List.mem_map.mpr ⟨r,hr,rfl⟩)
  exact List.mem_map.mpr ⟨s,hs,congrArg code he.symm⟩

#print axioms disjoint_pools
end NewFactor.Extra
