import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace TailCertificate.BitWheel

def expand : Nat → Nat → Nat → Nat
  | b, _, 0 => b
  | b, m, k+1 => expand (b ||| (b <<< m)) (2*m) k

theorem expand_sound (b m k j : Nat) (hm : 0 < m) (hj : j < m*2^k)
    (hb : b.testBit (j%m) = true) : (expand b m k).testBit j = true := by
  induction k generalizing b m with
  | zero =>
    have h : j < m := by simpa using hj
    simpa [expand, Nat.mod_eq_of_lt h] using hb
  | succ k ih =>
    rw [expand]
    apply ih _ _ (by omega)
    · simpa [pow_succ, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hj
    · let u := j%(2*m)
      have hu : u < 2*m := Nat.mod_lt _ (by omega)
      have huu : u%m = j%m := Nat.mod_mod_of_dvd _ (dvd_mul_left m 2)
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases h : u < m
      · left
        rwa [←huu, Nat.mod_eq_of_lt h] at hb
      · right
        have hle : m ≤ u := by omega
        have hsub : u-m < m := by omega
        have he : u-m = j%m := by
          rw [←huu,Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt hsub]
        change (b <<< m).testBit u = true
        simp [Nat.testBit_shiftLeft,hle,he,hb]

structure Entry where
  p : Nat
  inv : Nat
  base : Nat
  height : Nat
  squares : Nat

def Entry.valid (e : Entry) (W maxLen A B D : Nat) : Bool :=
  decide (0 < e.p ∧ (W*e.inv)%e.p=1%e.p ∧ maxLen+e.p ≤ e.p*2^e.height) &&
  (List.range e.p).all (fun i => e.squares.testBit (i^2%e.p)) &&
  (List.range e.p).all (fun i =>
    !(e.squares.testBit ((A*(W*i)+D)%e.p) && e.squares.testBit ((B*(W*i)+D)%e.p))
      || e.base.testBit i)

theorem entry_sound {e : Entry} {W maxLen A B D r j x y : Nat}
    (he : e.valid W maxLen A B D = true) (hj : j < maxLen)
    (hx : x^2 = A*(r+W*j)+D) (hy : y^2 = B*(r+W*j)+D) :
    ((expand e.base e.p e.height) >>> (r*e.inv%e.p)).testBit j = true := by
  simp only [Entry.valid, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨hp,hinv,hl⟩,hsq⟩,hbase⟩
  let u := r*e.inv%e.p
  let i := (u+j)%e.p
  have hu : u < e.p := Nat.mod_lt _ hp
  have hi : i < e.p := Nat.mod_lt _ hp
  have hc : W*i ≡ r+W*j [MOD e.p] := by
    calc
      W*i ≡ W*(u+j) [MOD e.p] := (Nat.mod_modEq _ _).mul_left W
      _ ≡ W*(r*e.inv+j) [MOD e.p] := ((Nat.mod_modEq _ _).add_right j).mul_left W
      _ = r*(W*e.inv)+W*j := by ring
      _ ≡ r*1+W*j [MOD e.p] := (Nat.ModEq.mul_left r hinv).add_right _
      _ = _ := by simp
  have sq (v : Nat) : e.squares.testBit (v^2%e.p) = true := by
    have h := List.all_eq_true.mp hsq (v%e.p) (List.mem_range.mpr (Nat.mod_lt _ hp))
    have hh : (v%e.p)^2 ≡ v^2 [MOD e.p] := (Nat.mod_modEq v e.p).pow 2
    simpa [show (v%e.p)^2%e.p = v^2%e.p from hh] using h
  have getmask (z t : Nat) (hz : z^2 = t*(r+W*j)+D) : e.squares.testBit ((t*(W*i)+D)%e.p) = true := by
    have ha : (t*(W*i)+D)%e.p = z^2%e.p := by rw [hz]; exact (hc.mul_left _).add_right _
    simpa [ha] using sq z
  have h := List.all_eq_true.mp hbase i (List.mem_range.mpr hi)
  have bi : e.base.testBit i = true := by simpa [getmask x A hx,getmask y B hy] using h
  rw [Nat.testBit_shiftRight]
  exact expand_sound _ _ _ _ hp (by change u+j < _;omega) bi

def walk (r : Nat) (z : Nat) : List Entry → Bool
  | [] => z == 0
  | e :: es => z == 0 || walk r (z &&& ((expand e.base e.p e.height) >>> (r*e.inv%e.p))) es

theorem walk_sound {W maxLen A B D r j x y : Nat} (hJ : j < maxLen)
    (hx : x^2 = A*(r+W*j)+D) (hy : y^2 = B*(r+W*j)+D) (es : List Entry)
    (hh : ∀ e ∈ es, e.valid W maxLen A B D = true) (z : Nat) (hz : z.testBit j = true) :
    walk r z es = false := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  induction es generalizing z with
  | nil => simpa [walk] using hn
  | cons e es ih =>
    have hbit := entry_sound (hh e (by simp)) hJ hx hy
    have hb : (z &&& ((expand e.base e.p e.height) >>> (r*e.inv%e.p))).testBit j = true := by
      rw [Nat.testBit_and,hz,hbit]; rfl
    have hn' : (z &&& ((expand e.base e.p e.height) >>> (r*e.inv%e.p))) ≠ 0 := by
      intro he; simp [he] at hb
    simp only [walk]
    rw [show (z == 0) = false by simpa using hn, Bool.false_or]
    exact ih (fun e' h' => hh e' (by simp [h'])) _ hb hn'

def cleared (es : List Entry) (len r : Nat) : Bool := walk r ((1 <<< len)-1) es

theorem clear_sound {W maxLen A B D r j x y : Nat} (hJ : j < maxLen)
    (hx : x^2 = A*(r+W*j)+D) (hy : y^2 = B*(r+W*j)+D) (es : List Entry)
    (hh : ∀ e ∈ es, e.valid W maxLen A B D = true) : cleared es maxLen r = false := by
  apply walk_sound hJ hx hy es hh
  simpa [Nat.shiftLeft_eq] using hJ

structure WheelTest where
  m : Nat
  excluded : Nat
  good : Nat
  squares : Nat

def WheelTest.valid (t : WheelTest) (A B D : Nat) : Bool :=
  decide (0 < t.m ∧ t.excluded ∣ t.m) &&
  (List.range t.m).all (fun i => t.squares.testBit (i^2%t.m)) &&
  (List.range t.m).all (fun i =>
    !(decide (i%t.excluded ≠ 0) && t.squares.testBit ((A*i+D)%t.m) &&
      t.squares.testBit ((B*i+D)%t.m)) || t.good.testBit i)

theorem wheel_residue {t : WheelTest} {A B D q x y : Nat} (hv : t.valid A B D = true)
    (hq : q%t.excluded ≠ 0) (hx : x^2 = A*q+D) (hy : y^2 = B*q+D) :
    t.good.testBit (q%t.m) = true := by
  simp only [WheelTest.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨hm,hd⟩,hsquares⟩,hgood⟩
  have h (a v : Nat) (he : v^2=a*q+D) : t.squares.testBit ((a*(q%t.m)+D)%t.m) = true := by
    have hbit := List.all_eq_true.mp hsquares (v%t.m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    have heq : (a*(q%t.m)+D)%t.m = (v%t.m)^2%t.m := by
      change a*(q%t.m)+D ≡ (v%t.m)^2 [MOD t.m]
      calc
        _ ≡ a*q+D [MOD t.m] := ((Nat.mod_modEq _ _).mul_left _).add_right _
        _ = v^2 := he.symm
        _ ≡ (v%t.m)^2 [MOD t.m] := ((Nat.mod_modEq v t.m).pow 2).symm
    rwa [heq]
  have hg := List.all_eq_true.mp hgood (q%t.m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  simpa [Nat.mod_mod_of_dvd q hd,hq,h A x hx,h B y hy] using hg

structure Stage where
  w : Nat
  reps : List Nat

def stage : List WheelTest → Stage
  | [] => ⟨1,[0]⟩
  | e :: es =>
    let st := stage es
    ⟨st.w*e.m, st.reps.flatMap (fun r =>
      ((List.range e.m).map (fun i => r+st.w*i)).filter (fun r' => e.good.testBit (r'%e.m)))⟩

theorem stage_cover (es : List WheelTest) (q : Nat)
    (h : ∀ e ∈ es, 0 < e.m ∧ e.good.testBit (q%e.m) = true) :
    ∃ r ∈ (stage es).reps, ∃ j, q = r + (stage es).w*j := by
  induction es with
  | nil => exact ⟨0,by simp [stage],q,by simp [stage]⟩
  | cons e es ih =>
    have ⟨he,hb⟩ := h e (by simp)
    obtain ⟨r,hr,j,hj⟩ := ih (fun t h' => h t (by simp [h']))
    let W := (stage es).w
    let r' := r+W*(j%e.m)
    have heq : r' ≡ q [MOD e.m] := by
      rw [hj]; exact ((Nat.mod_modEq _ _).mul_left W).add_left r
    refine ⟨r',List.mem_flatMap.mpr ⟨r,hr,List.mem_filter.mpr ⟨?_,?_⟩⟩,j/e.m,?_⟩
    · exact List.mem_map.mpr ⟨j%e.m,List.mem_range.mpr (Nat.mod_lt _ he),rfl⟩
    · change e.good.testBit (r'%e.m) = true; rwa [show r'%e.m=q%e.m from heq]
    · change q = r+W*(j%e.m)+W*e.m*(j/e.m)
      rw [hj]
      show r+W*j = _
      nth_rw 1 [←Nat.mod_add_div j e.m]; ring

theorem bounded_no_pair {A B D Q q : Nat} (wh : List WheelTest) (es : List Entry)
    (hq : q ≤ Q) (hn : ∀ e ∈ wh, q%e.excluded ≠ 0)
    (hw : ∀ e ∈ wh, e.valid A B D = true) (hpos : 0 < (stage wh).w)
    (hv : ∀ e ∈ es, e.valid (stage wh).w (Q/(stage wh).w+1) A B D = true)
    (hc : ∀ r ∈ (stage wh).reps, cleared es (Q/(stage wh).w+1) r = true) :
    ¬ ∃ x y : Nat, x^2=A*q+D ∧ y^2=B*q+D := by
  rintro ⟨x,y,hx,hy⟩
  have hres (e) (h : e ∈ wh) : 0 < e.m ∧ e.good.testBit (q%e.m) = true := by
    refine ⟨?_,wheel_residue (hw e h) (hn e h) hx hy⟩
    have z := hw e h
    simp only [WheelTest.valid,Bool.and_eq_true,decide_eq_true_eq] at z
    exact z.1.1.1
  obtain ⟨r,hr,j,hj⟩ := stage_cover wh q hres
  have hle : j ≤ Q/(stage wh).w := (Nat.le_div_iff_mul_le hpos).mpr (by
    rw [Nat.mul_comm]; omega)
  have ne := clear_sound (Nat.lt_succ_of_le hle) (hj ▸ hx) (hj ▸ hy) es hv
  rw [hc r hr] at ne; contradiction

#print axioms bounded_no_pair
end TailCertificate.BitWheel
