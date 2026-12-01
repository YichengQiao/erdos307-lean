import Erdos307.PairAudit.CoreWeights

namespace PairBits.CoreSearch

def isum (xs : List Nat) := (xs.map atom).sum

private theorem isum_cons (x : Nat) (xs : List Nat) : isum (x::xs) = atom x+isum xs := by simp [isum]
private theorem isum_append (xs ys : List Nat) : isum (xs++ys)=isum xs+isum ys := by simp [isum]

private theorem take_shift {x : Nat} {xs : List Nat} (hx : 0 < x) (hlt : ∀ y ∈ xs,x < y) (k : Nat) :
    isum (xs.take k) ≤ isum ((x::xs).take k) := by
  cases k with
  | zero => simp [isum]
  | succ k =>
    change isum (xs.take (k+1)) ≤ isum (x::xs.take k)
    rw [List.take_add_one,isum_append,isum_cons]
    have hh : isum (xs[k]?.toList) ≤ atom x := by
      cases h : xs[k]? with
      | none => simp [isum]
      | some y =>
        have hy := List.mem_of_getElem? h
        simpa [isum,atom] using (Nat.div_le_div_left (hlt y hy).le hx : unit/y ≤ unit/x)
    omega

theorem sum_le_prefix {xs v : List Nat} (hs : xs.Pairwise (· < ·)) (hp : ∀ x ∈ xs,0 < x)
    (hv : v.Sublist xs) : isum v ≤ isum (xs.take v.length) := by
  induction hv with
  | slnil => simp [isum]
  | cons x h ih =>
    have hh := List.pairwise_cons.mp hs
    exact (ih hh.2 (fun y hy => hp y (List.mem_cons_of_mem x hy))).trans
      (take_shift (hp x (by simp)) hh.1 _)
  | cons_cons x h ih =>
    have hh := List.pairwise_cons.mp hs
    simp only [List.length_cons,List.take_succ_cons,isum_cons]
    exact Nat.add_le_add_left (ih hh.2 (fun y hy => hp y (List.mem_cons_of_mem x hy))) _

/-- The next prime has at least as large a value as the array element at the
number of core elements still to be selected. -/
theorem rank_lower {xs v : List Nat} {r : Nat} (hs : xs.Pairwise (· < ·))
    (hv : (v++[r]).Sublist xs) : ∃ x,xs[v.length]?=some x ∧ x≤r := by
  induction xs generalizing v with
  | nil => have hh := hv.length_le; simp at hh
  | cons x xs ih =>
    obtain ⟨hlt,hst⟩ := List.pairwise_cons.mp hs
    cases v with
    | nil =>
      have hr : r ∈ x::xs := hv.subset (by simp)
      refine ⟨x,rfl,?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · rfl
      · exact (hlt r hr).le
    | cons b bs =>
      change (b::(bs++[r])).Sublist (x::xs) at hv
      change ∃ y,xs[bs.length]?=some y ∧ y≤r
      cases hv with
      | cons _ h => exact ih hst ((List.sublist_cons_self _ _).trans h)
      | cons_cons _ h => exact ih hst h

def bound (xs : List Nat) (n cur : Nat) :=
  cur+isum (xs.take n)+2*atom ((xs[n]?).getD 0)+60

theorem bound_sound {xs v : List Nat} {r n cur : Nat} (hs : xs.Pairwise (· < ·))
    (hp : ∀ x ∈ xs,0 < x) (hv : (v++[r]).Sublist xs) (hn : v.length=n)
    (ht : 2*unit < cur+isum v+2*atom r+60) : 2*unit < bound xs n cur := by
  obtain ⟨x,hx,hr⟩ := rank_lower hs hv
  have hxpos := hp x (List.mem_of_getElem? hx)
  have hw : atom r ≤ atom x := Nat.div_le_div_left hr hxpos
  have hv' : v.Sublist xs := (List.sublist_append_left _ _).trans hv
  have hsum := sum_le_prefix hs hp hv'
  subst n
  unfold bound
  simp only [hx,Option.getD_some]
  omega

#print axioms bound_sound
end PairBits.CoreSearch
