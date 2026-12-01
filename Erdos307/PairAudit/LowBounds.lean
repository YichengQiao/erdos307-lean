import Erdos307.PairAudit.LowCore

namespace PairBits.Low

def increasing (s : Packed) : Bool :=
  (List.range (s.length-1)).all (fun i => decide (s.atIndex i < s.atIndex (i+1)))

theorem at_mono {s : Packed} (h : increasing s = true) {i j : Nat}
    (hij : i ≤ j) (hj : j < s.length) : s.atIndex i ≤ s.atIndex j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    rw [this]
  | succ j ih =>
    by_cases hi : i ≤ j
    · have hstep := of_decide_eq_true (List.all_eq_true.mp h j
        (List.mem_range.mpr (show j < s.length-1 by omega)))
      exact Nat.le_trans (ih hi (by omega)) (Nat.le_of_lt hstep)
    · have : i = j+1 := by omega
      rw [this]

/-- Check a proposed gap index, independently of the algorithm which found it. -/
def gap (s : Packed) (lo hi k : Nat) : Bool :=
  decide (k ≤ s.length ∧ (k=0 ∨ s.atIndex (k-1)<lo) ∧
    (k=s.length ∨ hi<s.atIndex k))

theorem gap_sound {s : Packed} {lo hi k : Nat} (hs : increasing s = true)
    (hg : gap s lo hi k = true) {i : Nat} (hi' : i < s.length) :
    ¬(lo ≤ s.atIndex i ∧ s.atIndex i ≤ hi) := by
  intro ⟨hl,hr⟩
  obtain ⟨hlen,hlow,hhigh⟩ := of_decide_eq_true hg
  by_cases hh : i < k
  · have hle := at_mono hs (show i ≤ k-1 by omega) (show k-1 < s.length by omega)
    omega
  · have hle := at_mono hs (show k ≤ i by omega) hi'
    omega

/-- Lower-bound search proposes a gap. The boolean gap check validates it. -/
def lowerBound (s : Packed) (target : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if s.atIndex mid < target then lowerBound s target fuel (mid+1) hi
      else lowerBound s target fuel lo mid
    else lo

def rejectInterval (s : Packed) (lo hi : Nat) : Bool :=
  gap s lo hi (lowerBound s lo (s.length.log2 + 2) 0 s.length)

theorem reject_sound {s : Packed} {lo hi : Nat} (hs : increasing s = true)
    (hr : rejectInterval s lo hi = true) {i : Nat} (hb : i < s.length) :
    ¬(lo ≤ s.atIndex i ∧ s.atIndex i ≤ hi) := gap_sound hs hr hb

end PairBits.Low
