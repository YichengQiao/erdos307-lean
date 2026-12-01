import Erdos307.Level60Sectors
import Erdos307.Frame

namespace Erdos307.Side61
open Finset

private lemma mass60 {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) (n : S.card = 60) :
    mass S < 1003 / 500 := by
  have b := recipSum_le_first_primes h
  rw [n, show 60 = 59 + 1 from rfl, sum_range_succ, sum_first59, np59] at b
  exact lt_of_le_of_lt b (by unfold N59 P59; norm_num)

private lemma mass61 {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) (n : S.card = 61) :
    mass S < 201 / 100 := by
  have b := recipSum_le_first_primes h
  rw [n, sum_first61] at b
  exact lt_of_le_of_lt b (by unfold N59 P59; norm_num)

private lemma large_member {P Q : Finset ℕ} (hq : ∀ q ∈ Q, q.Prime)
    (k : P.card ≤ 4) (h : 57 ≤ Q.card) (swap : csum P = dprod Q) :
    ∃ r ∈ P, 10000 < r := by
  by_contra! small
  have a : dprod P ≤ 10000 ^ P.card := by
    simpa [dprod] using (prod_le_prod' (f := fun x : ℕ => x) (g := fun _ => 10000) small)
  have b : 2 ^ Q.card ≤ dprod Q := by
    simpa [dprod] using (prod_le_prod' (f := fun _ : ℕ => 2) (g := fun x => x)
      (fun q hq' => (hq q hq').two_le))
  have d : dprod P ≤ 10000 ^ 4 := a.trans (Nat.pow_le_pow_right (by decide) k)
  have c : csum P ≤ P.card * 10000 ^ 4 := by
    simpa [csum] using (sum_le_sum (s := P) (f := fun p => dprod P / p)
      (g := fun _ => 10000 ^ 4) (fun p _ => (Nat.div_le_self _ _).trans d))
  have lower := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans b
  rw [← swap] at lower
  omega

private def smallPrimes : Finset ℕ := {2,3,5,7}

private lemma small_cases :
    ∀ L ∈ smallPrimes.powerset, L.card ≤ 3 → L ≠ {2,3,5} → L ≠ {2,3,7} →
      (∑ p ∈ L, ((p : ℚ)⁻¹ - 1/11)) + 3/11 ≤ 61/66 := by decide +kernel

private lemma core_small {C : Finset ℕ} (h : ∀ p ∈ C, p.Prime) (k : C.card ≤ 3)
    (h₅ : C ≠ {2,3,5}) (h₇ : C ≠ {2,3,7}) : mass C ≤ 61/66 := by
  let L := C ∩ smallPrimes
  have sub : L ⊆ C := inter_subset_left
  have excl {T : Finset ℕ} (hn : T.card = 3) (hne : C ≠ T) : L ≠ T := by
    intro e
    apply hne
    subst T
    exact (eq_of_subset_of_card_le sub (by omega)).symm
  have cert := small_cases L (mem_powerset.mpr inter_subset_right) ((card_le_card sub).trans k)
    (excl (by decide) h₅) (excl (by decide) h₇)
  have bound (p) (hp : p ∈ C) :
      (p : ℚ)⁻¹ - 1/11 ≤ (if p ∈ smallPrimes then (p : ℚ)⁻¹ - 1/11 else 0) := by
    split_ifs with hm
    · rfl
    · have lo : 11 ≤ p := by
        by_contra! lt
        have pp := h p hp
        interval_cases p <;> first | exact hm (by decide) | exact (by decide : ¬ Nat.Prime _) pp
      have inv := inv_cast_le (by decide : 0 < 11) lo
      norm_num at inv ⊢
      linarith
  have sums := sum_le_sum bound
  rw [← sum_filter] at sums
  have filt : C.filter (· ∈ smallPrimes) = L := by ext; simp [L]
  rw [filt, sum_sub_distrib] at sums
  simp only [sum_const, nsmul_eq_mul] at sums
  have ck : (C.card : ℚ) ≤ 3 := by exact_mod_cast k
  unfold mass
  linarith

private lemma side_bound {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ Q, p.Prime)
    (eqn : mass P * mass Q = 1) (n : (P ∪ Q).card = 61) : 5 ≤ P.card := by
  by_contra! k
  have div : (csum P : ℚ) / dprod P * ((csum Q : ℚ) / dprod Q) = 1 := by
    rw [← recipSum_eq P hP, ← recipSum_eq Q hQ]; exact eqn
  obtain ⟨sw, sw'⟩ := solution_structure (rigidity_coprime P hP) (rigidity_coprime Q hQ)
    (dprod_pos hP).ne' (dprod_pos hQ).ne' div
  have dis := solution_disjoint hP hQ sw'
  have card := card_union_of_disjoint dis
  obtain ⟨r, hr, big⟩ := large_member hQ (by omega) (by omega) sw
  let U := P ∪ Q
  let C := P.erase r
  have hrU : r ∈ U := mem_union_left _ hr
  have primeU (p) (hp : p ∈ U) : p.Prime := (mem_union.mp hp).elim (hP p) (hQ p)
  have primeC (p) (hp : p ∈ C) : p.Prime := hP p (mem_of_mem_erase hp)
  have nr : r ∉ C := notMem_erase _ _
  have kc : C.card ≤ 3 := by dsimp [C]; rw [card_erase_of_mem hr]; omega
  have mr : (r : ℚ)⁻¹ ≤ 1/10000 := by
    simpa [one_div] using inv_cast_le (by decide : 0 < 10000) big.le
  have sc : mass P = mass C + (r : ℚ)⁻¹ := by
    simpa [mass, C] using (sum_erase_add _ (fun p : ℕ => (p : ℚ)⁻¹) hr).symm
  have su : mass U = mass (U.erase r) + (r : ℚ)⁻¹ := by
    simpa [mass] using (sum_erase_add _ (fun p : ℕ => (p : ℚ)⁻¹) hrU).symm
  have ss : mass U = mass P + mass Q := sum_union dis
  have xnn : 0 ≤ mass P := sum_nonneg (fun _ _ => by positivity)
  have xp : 0 < mass P := xnn.lt_of_ne' (fun h => by rw [h] at eqn; norm_num at eqn)
  have lo : 2 ≤ mass U := ss ▸ recip_sum_ge_two xp eqn
  have nk : (U.erase r).card = 60 := by rw [card_erase_of_mem hrU]; change (P ∪ Q).card - 1 = 60; omega
  have up := mass60 (S := U.erase r) (fun p hp => primeU p (mem_of_mem_erase hp)) nk
  have forced (m : ℕ) (hm : m.Prime) (hm41 : m ≤ 41) : m ∈ U := by
    by_contra miss
    have ne : m ∉ U.erase r := fun h => miss (mem_of_mem_erase h)
    have bound := mass61 (S := insert m (U.erase r)) (fun p hp => by
      rcases mem_insert.mp hp with rfl | h
      · exact hm
      · exact primeU p (mem_of_mem_erase h)) (by rw [card_insert_of_notMem ne,nk])
    have add : mass (insert m (U.erase r)) = (m : ℚ)⁻¹ + mass (U.erase r) := sum_insert ne
    have inv := inv_cast_le hm.pos hm41
    norm_num at inv
    linarith
  have shape : C = {2,3,5} ∨ C = {2,3,7} := by
    by_contra! h
    have core := core_small primeC kc h.1 h.2
    let c : ℚ := 61/66 + 1/10000
    let j : ℚ := 1003/500 + 1/10000
    have hx : mass P ≤ c := by dsimp [c]; linarith
    have hj : mass P + mass Q ≤ j := by dsimp [j]; linarith
    have sep : 0 < c*c-j*c+1 := by norm_num [j,c]
    have diff : 0 ≤ j-c-mass P := by dsimp [j,c] at *; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) diff, mul_le_mul_of_nonneg_left hj xnn]
  have recP : C ∪ {r} = P := by
    ext p
    by_cases e : p = r
    · subst p; simp [C, hr]
    · simp [C, e]
  have swC := csum_insert_prime nr (hP r hr).pos
  rw [recP, sw] at swC
  have collision (m : ℕ) (hm : m ∈ U) (notC : m ∉ C) (lt : m < r) : m ∣ dprod Q := by
    have mQ : m ∈ Q := (mem_union.mp hm).resolve_left (fun mp => notC (mem_erase.mpr ⟨lt.ne, mp⟩))
    exact dvd_prod_of_mem (fun z => z) mQ
  rcases shape with h | h
  · have a := collision 31 (forced 31 (by decide) (by decide)) (by rw [h]; decide) (by omega)
    have n₅ : csum C = 31 := by rw [h]; decide
    have d₅ : dprod C = 30 := by rw [h]; decide
    rw [swC, n₅, d₅] at a; omega
  · have a := collision 41 (forced 41 (by decide) (by decide)) (by rw [h]; decide) (by omega)
    have n₇ : csum C = 41 := by rw [h]; decide
    have d₇ : dprod C = 42 := by rw [h]; decide
    rw [swC, n₇, d₇] at a; omega

/-- Both sides of a prime reciprocal-sum solution on 61 distinct primes contain at least five primes. -/
theorem five_each_of_sixtyone {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ Q, p.Prime)
    (eqn : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (n : (P ∪ Q).card = 61) :
    5 ≤ P.card ∧ 5 ≤ Q.card :=
  ⟨side_bound hP hQ eqn n, side_bound hQ hP (by rw [mul_comm]; exact eqn)
    (by rw [union_comm]; exact n)⟩

#print axioms five_each_of_sixtyone
end Erdos307.Side61
