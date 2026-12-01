import Erdos307.Level60Sectors
import Erdos307.Frame

namespace Erdos307.ThreeSide
open Finset

private def table : Finset ℕ := (range 1280).filter Nat.Prime

private def weight (p : ℕ) : ℚ := if p.Prime then (p : ℚ)⁻¹ - (1280 : ℚ)⁻¹ else 0
private def initialWeight (n : ℕ) : ℚ := ∑ p ∈ range n, weight p

private lemma next_block {n k t : ℕ} (prev : initialWeight n ≤ (k : ℚ)/1000000000)
    (block : (∑ i ∈ range 32, weight (n+i)) ≤ (t : ℚ)/1000000000) :
    initialWeight (n+32) ≤ ((k+t : ℕ) : ℚ)/1000000000 := by
  rw [initialWeight, sum_range_add]; change initialWeight n + _ ≤ _
  push_cast; linarith

set_option maxHeartbeats 6000000 in
/-- Each block bounds 32 consecutive denominators by a rational upper bound.
The final sum is certified without reducing one product of all 207 primes. -/
private lemma table_bound :
    (∑ p ∈ table, ((p : ℚ)⁻¹ - (1280 : ℚ)⁻¹)) + 207 * (1280 : ℚ)⁻¹ < 2233/1000 := by
  have b0 : initialWeight 0 ≤ (0 : ℚ)/1000000000 := by simp [initialWeight]
  have b32 : initialWeight 32 ≤ (1557103089 : ℚ)/1000000000 :=
    next_block (n := 0) (k := 0) (t := 1557103089) b0 (by decide +kernel)
  have b64 : initialWeight 64 ≤ (1699794542 : ℚ)/1000000000 :=
    next_block (n := 32) (k := 1557103089) (t := 142691453) b32 (by decide +kernel)
  have b96 : initialWeight 96 ≤ (1773757932 : ℚ)/1000000000 :=
    next_block (n := 64) (k := 1699794542) (t := 73963390) b64 (by decide +kernel)
  have b128 : initialWeight 128 ≤ (1833451871 : ℚ)/1000000000 :=
    next_block (n := 96) (k := 1773757932) (t := 59693939) b96 (by decide +kernel)
  have b160 : initialWeight 160 ≤ (1870594829 : ℚ)/1000000000 :=
    next_block (n := 128) (k := 1833451871) (t := 37142958) b128 (by decide +kernel)
  have b192 : initialWeight 192 ≤ (1900157728 : ℚ)/1000000000 :=
    next_block (n := 160) (k := 1870594829) (t := 29562899) b160 (by decide +kernel)
  have b224 : initialWeight 224 ≤ (1920757737 : ℚ)/1000000000 :=
    next_block (n := 192) (k := 1900157728) (t := 20600009) b192 (by decide +kernel)
  have b256 : initialWeight 256 ≤ (1941451726 : ℚ)/1000000000 :=
    next_block (n := 224) (k := 1920757737) (t := 20693989) b224 (by decide +kernel)
  have b288 : initialWeight 288 ≤ (1961786216 : ℚ)/1000000000 :=
    next_block (n := 256) (k := 1941451726) (t := 20334490) b256 (by decide +kernel)
  have b320 : initialWeight 320 ≤ (1974115164 : ℚ)/1000000000 :=
    next_block (n := 288) (k := 1961786216) (t := 12328948) b288 (by decide +kernel)
  have b352 : initialWeight 352 ≤ (1982725848 : ℚ)/1000000000 :=
    next_block (n := 320) (k := 1974115164) (t := 8610684) b320 (by decide +kernel)
  have b384 : initialWeight 384 ≤ (1994311978 : ℚ)/1000000000 :=
    next_block (n := 352) (k := 1982725848) (t := 11586130) b352 (by decide +kernel)
  have b416 : initialWeight 416 ≤ (2001215319 : ℚ)/1000000000 :=
    next_block (n := 384) (k := 1994311978) (t := 6903341) b384 (by decide +kernel)
  have b448 : initialWeight 448 ≤ (2010454648 : ℚ)/1000000000 :=
    next_block (n := 416) (k := 2001215319) (t := 9239329) b416 (by decide +kernel)
  have b480 : initialWeight 480 ≤ (2018740541 : ℚ)/1000000000 :=
    next_block (n := 448) (k := 2010454648) (t := 8285893) b448 (by decide +kernel)
  have b512 : initialWeight 512 ≤ (2024881058 : ℚ)/1000000000 :=
    next_block (n := 480) (k := 2018740541) (t := 6140517) b480 (by decide +kernel)
  have b544 : initialWeight 544 ≤ (2028217169 : ℚ)/1000000000 :=
    next_block (n := 512) (k := 2024881058) (t := 3336111) b512 (by decide +kernel)
  have b576 : initialWeight 576 ≤ (2033219389 : ℚ)/1000000000 :=
    next_block (n := 544) (k := 2028217169) (t := 5002220) b544 (by decide +kernel)
  have b608 : initialWeight 608 ≤ (2038635702 : ℚ)/1000000000 :=
    next_block (n := 576) (k := 2033219389) (t := 5416313) b576 (by decide +kernel)
  have b640 : initialWeight 640 ≤ (2041963066 : ℚ)/1000000000 :=
    next_block (n := 608) (k := 2038635702) (t := 3327364) b608 (by decide +kernel)
  have b672 : initialWeight 672 ≤ (2046498140 : ℚ)/1000000000 :=
    next_block (n := 640) (k := 2041963066) (t := 4535074) b640 (by decide +kernel)
  have b704 : initialWeight 704 ≤ (2049892722 : ℚ)/1000000000 :=
    next_block (n := 672) (k := 2046498140) (t := 3394582) b672 (by decide +kernel)
  have b736 : initialWeight 736 ≤ (2052308754 : ℚ)/1000000000 :=
    next_block (n := 704) (k := 2049892722) (t := 2416032) b704 (by decide +kernel)
  have b768 : initialWeight 768 ≤ (2055068203 : ℚ)/1000000000 :=
    next_block (n := 736) (k := 2052308754) (t := 2759449) b736 (by decide +kernel)
  have b800 : initialWeight 800 ≤ (2057062611 : ℚ)/1000000000 :=
    next_block (n := 768) (k := 2055068203) (t := 1994408) b768 (by decide +kernel)
  have b832 : initialWeight 832 ≤ (2059692808 : ℚ)/1000000000 :=
    next_block (n := 800) (k := 2057062611) (t := 2630197) b800 (by decide +kernel)
  have b864 : initialWeight 864 ≤ (2061640543 : ℚ)/1000000000 :=
    next_block (n := 832) (k := 2059692808) (t := 1947735) b832 (by decide +kernel)
  have b896 : initialWeight 896 ≤ (2063050767 : ℚ)/1000000000 :=
    next_block (n := 864) (k := 2061640543) (t := 1410224) b864 (by decide +kernel)
  have b928 : initialWeight 928 ≤ (2063995388 : ℚ)/1000000000 :=
    next_block (n := 896) (k := 2063050767) (t := 944621) b896 (by decide +kernel)
  have b960 : initialWeight 960 ≤ (2065400786 : ℚ)/1000000000 :=
    next_block (n := 928) (k := 2063995388) (t := 1405398) b928 (by decide +kernel)
  have b992 : initialWeight 992 ≤ (2066608448 : ℚ)/1000000000 :=
    next_block (n := 960) (k := 2065400786) (t := 1207662) b960 (by decide +kernel)
  have b1024 : initialWeight 1024 ≤ (2067644243 : ℚ)/1000000000 :=
    next_block (n := 992) (k := 2066608448) (t := 1035795) b992 (by decide +kernel)
  have b1056 : initialWeight 1056 ≤ (2068543209 : ℚ)/1000000000 :=
    next_block (n := 1024) (k := 2067644243) (t := 898966) b1024 (by decide +kernel)
  have b1088 : initialWeight 1088 ≤ (2069156869 : ℚ)/1000000000 :=
    next_block (n := 1056) (k := 2068543209) (t := 613660) b1056 (by decide +kernel)
  have b1120 : initialWeight 1120 ≤ (2069916041 : ℚ)/1000000000 :=
    next_block (n := 1088) (k := 2069156869) (t := 759172) b1088 (by decide +kernel)
  have b1152 : initialWeight 1152 ≤ (2070217313 : ℚ)/1000000000 :=
    next_block (n := 1120) (k := 2069916041) (t := 301272) b1120 (by decide +kernel)
  have b1184 : initialWeight 1184 ≤ (2070520174 : ℚ)/1000000000 :=
    next_block (n := 1152) (k := 2070217313) (t := 302861) b1152 (by decide +kernel)
  have b1216 : initialWeight 1216 ≤ (2070732900 : ℚ)/1000000000 :=
    next_block (n := 1184) (k := 2070520174) (t := 212726) b1184 (by decide +kernel)
  have b1248 : initialWeight 1248 ≤ (2070900431 : ℚ)/1000000000 :=
    next_block (n := 1216) (k := 2070732900) (t := 167531) b1216 (by decide +kernel)
  have b1280 : initialWeight 1280 ≤ (2070935301 : ℚ)/1000000000 :=
    next_block (n := 1248) (k := 2070900431) (t := 34870) b1248 (by decide +kernel)
  rw [table, sum_filter]
  change initialWeight 1280 + _ < _
  linarith

private lemma clipped {S W : Finset ℕ} {b : ℕ} (hb : 0 < b)
    (outside : ∀ p ∈ S, p ∉ W → b ≤ p) :
    mass S ≤ (∑ p ∈ S ∩ W, ((p : ℚ)⁻¹ - (b : ℚ)⁻¹)) + S.card * (b : ℚ)⁻¹ := by
  have point (p) (hp : p ∈ S) : (p : ℚ)⁻¹ - (b : ℚ)⁻¹ ≤
      (if p ∈ W then (p : ℚ)⁻¹ - (b : ℚ)⁻¹ else 0) := by
    split_ifs with hw
    · rfl
    · exact sub_nonpos.mpr (inv_cast_le hb (outside p hp hw))
  have sums := sum_le_sum point
  rw [← sum_filter] at sums
  have filt : S.filter (· ∈ W) = S ∩ W := by ext; simp
  rw [filt, sum_sub_distrib] at sums
  simp only [sum_const, nsmul_eq_mul] at sums
  unfold mass; linarith

private lemma mass207 {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (k : S.card ≤ 207) :
    mass S < 2233/1000 := by
  have bounded := clipped (S := S) (W := table) (by decide : 0 < 1280) (by
    intro p hs h
    by_contra! lt
    exact h (mem_filter.mpr ⟨mem_range.mpr lt, hp p hs⟩))
  have subset : S ∩ table ⊆ table := inter_subset_right
  have inc := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℚ)⁻¹ - (1280 : ℚ)⁻¹) subset
    (fun p ht _ => sub_nonneg.mpr (inv_cast_le (mem_filter.mp ht).2.pos
      (mem_range.mp (mem_filter.mp ht).1).le))
  have ck : (S.card : ℚ) ≤ 207 := by exact_mod_cast k
  linarith [table_bound]

private def low : Finset ℕ := {2,3,5,7}

private lemma small_pairs :
    ∀ L ∈ low.powerset, L.card ≤ 2 → L ≠ {2,3} → L ≠ {2,5} → L ≠ {2,7} →
      (∑ p ∈ L, ((p : ℚ)⁻¹ - (11 : ℚ)⁻¹)) + 2 * (11 : ℚ)⁻¹ ≤ 13/22 := by decide +kernel

private lemma pair_mass {C : Finset ℕ} (hp : ∀ p ∈ C, p.Prime) (k : C.card ≤ 2)
    (e3 : C ≠ {2,3}) (e5 : C ≠ {2,5}) (e7 : C ≠ {2,7}) : mass C ≤ 13/22 := by
  let L := C ∩ low
  have sub : L ⊆ C := inter_subset_left
  have ex {T : Finset ℕ} (sz : T.card = 2) (ne : C ≠ T) : L ≠ T := by
    intro e; apply ne; subst T
    exact (eq_of_subset_of_card_le sub (by omega)).symm
  have z := small_pairs L (mem_powerset.mpr inter_subset_right) ((card_le_card sub).trans k)
    (ex (by decide) e3) (ex (by decide) e5) (ex (by decide) e7)
  have a := clipped (S := C) (W := low) (by decide : 0 < 11) (by
    intro p hc hl
    by_contra! lt
    have pp := hp p hc
    interval_cases p <;> first | exact hl (by decide) | exact (by decide : ¬ Nat.Prime _) pp)
  have cardQ : (C.card : ℚ) ≤ 2 := by exact_mod_cast k
  dsimp [L] at z; linarith

private lemma incompatible {x y c j : ℚ} (nn : 0 ≤ x) (product : x*y = 1)
    (xc : x ≤ c) (total : x+y ≤ j) (slope : 2*c ≤ j) (sep : 0 < c*c-j*c+1) : False := by
  have nonneg : 0 ≤ j-c-x := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr xc) nonneg, mul_le_mul_of_nonneg_left total nn]

/-- Any solution with at most three primes on one specified side needs at least
208 distinct primes in total. All primes in the assertion are unbounded. -/
theorem three_primes_require_208 {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (eqn : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1) (k : P.card ≤ 3) :
    208 ≤ (P ∪ Q).card := by
  by_contra! short
  let U := P ∪ Q
  have eqm : mass P * mass Q = 1 := eqn
  have nq : Q.Nonempty := by
    by_cases empty : Q = ∅
    · simp [empty] at eqn
    · exact nonempty_iff_ne_empty.mpr empty
  have barrier := erdos307_barrier_closed hP hQ nq eqn
  have some_large : ∃ r ∈ P, 10000 < r := by
    by_contra! small
    have a : dprod P ≤ 10000 ^ P.card := by
      simpa [dprod] using (prod_le_prod' (f := fun x : ℕ => x) (g := fun _ => 10000) small)
    have a' : dprod P ≤ 10000 ^ 3 := a.trans (Nat.pow_le_pow_right (by decide) k)
    have bound : (dprod P : ℚ) ≤ 10000 ^ 3 := by exact_mod_cast a'
    have sq := mul_self_le_mul_self (show 0 ≤ (dprod P : ℚ) by positivity) bound
    nlinarith
  obtain ⟨r, hr, big⟩ := some_large
  let C := P.erase r
  have hrU : r ∈ U := mem_union_left _ hr
  have primeU (p) (hp : p ∈ U) : p.Prime := (mem_union.mp hp).elim (hP p) (hQ p)
  have primeC (p) (hp : p ∈ C) : p.Prime := hP p (mem_of_mem_erase hp)
  have cardC : C.card ≤ 2 := by dsimp [C]; rw [card_erase_of_mem hr]; omega
  have smallU : U.card ≤ 207 := by dsimp [U]; omega
  have mr : (r : ℚ)⁻¹ ≤ 1/10000 := by simpa [one_div] using inv_cast_le (by decide : 0 < 10000) big.le
  have sc : mass P = mass C + (r : ℚ)⁻¹ := by
    simpa [mass, C] using (sum_erase_add _ (fun p : ℕ => (p : ℚ)⁻¹) hr).symm
  have su : mass U = mass (U.erase r) + (r : ℚ)⁻¹ := by
    simpa [mass] using (sum_erase_add _ (fun p : ℕ => (p : ℚ)⁻¹) hrU).symm
  have div : (csum P : ℚ) / dprod P * ((csum Q : ℚ) / dprod Q) = 1 := by
    rw [← recipSum_eq P hP, ← recipSum_eq Q hQ]; exact eqn
  obtain ⟨sw, sw'⟩ := solution_structure (rigidity_coprime P hP) (rigidity_coprime Q hQ)
    (dprod_pos hP).ne' (dprod_pos hQ).ne' div
  have ss : mass U = mass P + mass Q := sum_union (solution_disjoint hP hQ sw')
  have xnn : 0 ≤ mass P := sum_nonneg (fun _ _ => by positivity)
  have recP : C ∪ {r} = P := by
    ext p
    by_cases e : p = r
    · subst p; simp [C, hr]
    · simp [C, e]
  have recurrence := csum_insert_prime (S := C) (notMem_erase r P) (hP r hr).pos
  rw [recP, sw] at recurrence
  have missing (m : ℕ) (hm : m.Prime) (lt : m < r) (out : m ∉ C)
      (nd : ¬ m ∣ r * csum C + dprod C) :
      mass P + mass Q ≤ 2233/1000 + 1/10000 - (m : ℚ)⁻¹ := by
    have miss : m ∉ U := by
      intro inU
      have mq := (mem_union.mp inU).resolve_left (fun mp => out (mem_erase.mpr ⟨lt.ne,mp⟩))
      apply nd
      rw [← recurrence]
      exact dvd_prod_of_mem (fun z => z) mq
    have miss' : m ∉ U.erase r := fun hm => miss (mem_of_mem_erase hm)
    have cadd : (insert m (U.erase r)).card ≤ 207 := by
      rw [card_insert_of_notMem miss', card_erase_of_mem hrU]
      have pos := card_pos.mpr (show U.Nonempty from ⟨r,hrU⟩)
      omega
    have allPrime (p) (h : p ∈ insert m (U.erase r)) : p.Prime := by
      rcases mem_insert.mp h with rfl | h
      · exact hm
      · exact primeU p (mem_of_mem_erase h)
    have bound := mass207 allPrime cadd
    have add : mass (insert m (U.erase r)) = (m : ℚ)⁻¹ + mass (U.erase r) := sum_insert miss'
    linarith
  by_cases e3 : C = {2,3}
  · have num : csum C = 5 := by rw [e3]; decide
    have den : dprod C = 6 := by rw [e3]; decide
    have val : mass C = 5/6 := by rw [e3]; decide +kernel
    have b := missing 5 (by decide) (by omega) (by rw [e3]; decide) (by rw [num,den]; omega)
    exact incompatible xnn eqm (c := 5/6 + 1/10000) (by linarith) b (by norm_num) (by norm_num)
  by_cases e5 : C = {2,5}
  · have num : csum C = 7 := by rw [e5]; decide
    have den : dprod C = 10 := by rw [e5]; decide
    have val : mass C = 7/10 := by rw [e5]; decide +kernel
    have b := missing 7 (by decide) (by omega) (by rw [e5]; decide) (by rw [num,den]; omega)
    exact incompatible xnn eqm (c := 7/10 + 1/10000) (by linarith) b (by norm_num) (by norm_num)
  by_cases e7 : C = {2,7}
  · have num : csum C = 9 := by rw [e7]; decide
    have den : dprod C = 14 := by rw [e7]; decide
    have val : mass C = 9/14 := by rw [e7]; decide +kernel
    have b := missing 3 (by decide) (by omega) (by rw [e7]; decide) (by rw [num,den]; omega)
    exact incompatible xnn eqm (c := 9/14 + 1/10000) (by linarith) b (by norm_num) (by norm_num)
  have lowMass := pair_mass primeC cardC e3 e5 e7
  have total := mass207 primeU smallU
  exact incompatible xnn eqm (c := 13/22 + 1/10000) (j := 2233/1000)
    (by linarith) (by linarith) (by norm_num) (by norm_num)

#print axioms three_primes_require_208
end Erdos307.ThreeSide
