import Erdos307.PairAudit.CoreEnum

namespace PairBits.CoreSearch

/-- The leaf sees the core weight, its cumulative XOR, the reversed selected
primes, and the remaining ordered list in which the penultimate prime must lie. -/
abbrev Leaf := Nat → Nat → List Nat → List Nat → Bool
def walk (tag : Nat → Nat) (leaf : Leaf) : List Nat → Nat → Nat → Nat → List Nat → Bool
  | xs,0,cur,sig,chosen => leaf cur sig chosen xs
  | [],_+1,_,_,_ => true
  | x::xs,n+1,cur,sig,chosen =>
    if bound (x::xs) (n+1) cur ≤ 2*unit then true else
      walk tag leaf xs n (cur+atom x) (sig ^^^ tag x) (x::chosen) &&
      walk tag leaf xs (n+1) cur sig chosen

theorem walk_sound (tag : Nat → Nat) (leaf : Leaf) (xs : List Nat)
    (hs : xs.Pairwise (· < ·)) (hp : ∀ x ∈ xs,0 < x) (n cur sig : Nat) (chosen v : List Nat)
    (r : Nat) (hv : (v++[r]).Sublist xs) (hlen : v.length=n)
    (hcut : 2*unit < cur+isum v+2*atom r+60) (hw : walk tag leaf xs n cur sig chosen = true) :
    ∃ rest,r ∈ rest ∧ leaf (cur+isum v) (v.foldl (fun k p => k ^^^ tag p) sig) (v.reverse++chosen) rest = true := by
  induction xs generalizing n cur sig chosen v with
  | nil => have ht := hv.length_le; simp at ht
  | cons x xs ih =>
    have hsl := (List.pairwise_cons.mp hs).2
    have hpl (p : Nat) (h : p ∈ xs) := hp p (List.mem_cons_of_mem x h)
    cases n with
    | zero =>
      have hn := List.length_eq_zero_iff.mp hlen
      subst v
      refine ⟨x::xs,hv.subset (by simp),?_⟩
      simpa [walk,isum] using hw
    | succ n =>
      have hk := bound_sound hs hp hv hlen hcut
      rw [walk,if_neg (Nat.not_le.mpr hk),Bool.and_eq_true] at hw
      cases v with
      | nil => simp at hlen
      | cons b bs =>
        change (b::(bs++[r])).Sublist (x::xs) at hv
        cases hv with
        | cons _ h => exact ih hsl hpl (n+1) cur sig chosen (b::bs) h hlen hcut hw.2
        | cons_cons _ h =>
          have he : isum (x::bs) = atom x+isum bs := by simp [isum]
          have hcut' : 2*unit < cur+atom x+isum bs+2*atom r+60 := by simpa [he,Nat.add_assoc] using hcut
          have hn : bs.length=n := by simpa using hlen
          obtain ⟨rest,hr,hf⟩ := ih hsl hpl n (cur+atom x) (sig ^^^ tag x) (x::chosen) bs h hn hcut' hw.1
          exact ⟨rest,hr,by simpa [he,Nat.add_assoc,List.append_assoc] using hf⟩

#print axioms walk_sound
end PairBits.CoreSearch
