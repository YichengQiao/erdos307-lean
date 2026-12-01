import Erdos307.PairAudit.CoreReduction

namespace PairBits.CoreSearch
open Erdos307 Finset PairBits.Dictionary
set_option maxRecDepth 4096

/-- For a tail larger than 2000, its fixed-point mass is at most the mass
of 2001 at every internal node, before the penultimate prime is selected. -/
def highBound (xs : List Nat) (n cur : Nat) :=
  cur+isum (xs.take n)+atom ((xs[n]?).getD 0)+atom 2001+60

theorem highBound_sound {xs v : List Nat} {r n cur : Nat} (hs : xs.Pairwise (· < ·))
    (hp : ∀ x ∈ xs,0 < x) (hv : (v++[r]).Sublist xs) (hn : v.length=n)
    (ht : 2*unit < cur+isum v+atom r+atom 2001+60) : 2*unit < highBound xs n cur := by
  obtain ⟨x,hx,hr⟩ := rank_lower hs hv
  have hxpos := hp x (List.mem_of_getElem? hx)
  have hw : atom r ≤ atom x := Nat.div_le_div_left hr hxpos
  have hv' : v.Sublist xs := (List.sublist_append_left _ _).trans hv
  have hsum := sum_le_prefix hs hp hv'
  subst n
  unfold highBound
  simp only [hx,Option.getD_some]
  omega

def highWalk (tag : Nat → Nat) (leaf : Leaf) : List Nat → Nat → Nat → Nat → List Nat → Bool
  | xs,0,cur,sig,chosen => leaf cur sig chosen xs
  | [],_+1,_,_,_ => true
  | x::xs,n+1,cur,sig,chosen =>
    if highBound (x::xs) (n+1) cur ≤ 2*unit then true else
      highWalk tag leaf xs n (cur+atom x) (sig ^^^ tag x) (x::chosen) &&
      highWalk tag leaf xs (n+1) cur sig chosen

theorem highWalk_sound (tag : Nat → Nat) (leaf : Leaf) (xs : List Nat)
    (hs : xs.Pairwise (· < ·)) (hp : ∀ x ∈ xs,0 < x) (n cur sig : Nat) (chosen v : List Nat)
    (r : Nat) (hv : (v++[r]).Sublist xs) (hlen : v.length=n)
    (hcut : 2*unit < cur+isum v+atom r+atom 2001+60) (hw : highWalk tag leaf xs n cur sig chosen = true) :
    ∃ rest,rest.Pairwise (· < ·) ∧ r ∈ rest ∧ leaf (cur+isum v) (v.foldl (fun k p => k ^^^ tag p) sig) (v.reverse++chosen) rest = true := by
  induction xs generalizing n cur sig chosen v with
  | nil => have ht := hv.length_le; simp at ht
  | cons x xs ih =>
    have hsl := (List.pairwise_cons.mp hs).2
    have hpl (p : Nat) (h : p ∈ xs) := hp p (List.mem_cons_of_mem x h)
    cases n with
    | zero =>
      have hn := List.length_eq_zero_iff.mp hlen
      subst v
      refine ⟨x::xs,hs,hv.subset (by simp),?_⟩
      simpa [highWalk,isum] using hw
    | succ n =>
      have hk := highBound_sound hs hp hv hlen hcut
      rw [highWalk,if_neg (Nat.not_le.mpr hk),Bool.and_eq_true] at hw
      cases v with
      | nil => simp at hlen
      | cons b bs =>
        change (b::(bs++[r])).Sublist (x::xs) at hv
        cases hv with
        | cons _ h => exact ih hsl hpl (n+1) cur sig chosen (b::bs) h hlen hcut hw.2
        | cons_cons _ h =>
          have he : isum (x::bs) = atom x+isum bs := by simp [isum]
          have hcut' : 2*unit < cur+atom x+isum bs+atom r+atom 2001+60 := by simpa [he,Nat.add_assoc] using hcut
          have hn : bs.length=n := by simpa using hlen
          obtain ⟨rest,hord,hr,hf⟩ := ih hsl hpl n (cur+atom x) (sig ^^^ tag x) (x::chosen) bs h hn hcut' hw.1
          exact ⟨rest,hord,hr,by simpa [he,Nat.add_assoc,List.append_assoc] using hf⟩

def highRun (tag : Nat → Nat) (test : Leaf) :=
  highWalk tag test options 31 (isum forcedSmall) (forcedSmall.foldl (fun k p => k ^^^ tag p) 0) forcedSmall.reverse

theorem highRun_complete {U : Finset Nat} (hp : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    (cy : IsCycle U) {m r : Nat} (hm : m ∈ U) (hr : r ∈ U.erase m)
    (hrm : r < m) (hrmax : ∀ p ∈ U.erase m, p ≤ r) (hs : mass (U.erase m) < 2)
    (hmgt : 2000 < m) (heads : List Nat) (hh : ∀ p ∈ heads,p ∈ U.erase m ∧ p≠2)
    (check : Leaf) (hcheck : highRun (tagOf heads) check = true) :
    ∃ core rest : List Nat, core.Pairwise (· < ·) ∧ core.toFinset=(U.erase m).erase r ∧
      rest.Pairwise (· < ·) ∧ r ∈ rest ∧ check (weight core.toFinset) (tagOf heads r ^^^ tagOf heads m) core.reverse rest = true := by
  have h2 := mass_of_cycle hp cy
  obtain ⟨v,hv,hlen,hpair,heq,hweight⟩ := actual_core hp hc cy h2 hm hr hrm hrmax
  have hbounds := leaf_bounds hp hc h2 hm hr hrm hs
  dsimp only at hbounds
  have hbound := hbounds.2.2.1 2000 hmgt
  rw [hweight] at hbound
  have hcut : 2*unit < isum forcedSmall+isum v+atom r+atom 2001+60 := by omega
  unfold highRun at hcheck
  obtain ⟨rest,hord,hrest,hit⟩ := highWalk_sound (tagOf heads) check options options_sorted
    (fun _ h => options_pos h) 31 (isum forcedSmall)
    (forcedSmall.foldl (fun k p => k ^^^ tagOf heads p) 0) forcedSmall.reverse v r hv hlen hcut hcheck
  have hnot : r ∉ forcedSmall++v := by
    intro h
    have h' := List.mem_toFinset.mpr h
    rw [heq] at h'
    exact (Finset.mem_erase.mp h').1 rfl
  have hset : (r::(forcedSmall++v)).toFinset=U.erase m := by
    simp only [List.toFinset_cons,heq,Finset.insert_erase hr]
  have hsig := cycle_core_xor hp cy hm (List.nodup_cons.mpr ⟨hnot,hpair.nodup⟩) hset hh
  have he : (forcedSmall++v).foldl (fun k p => k ^^^ tagOf heads p) 0 =
      tagOf heads r ^^^ tagOf heads m := by
        rw [fold_tag,Nat.zero_xor]
        exact hsig
  rw [List.foldl_append] at he
  refine ⟨forcedSmall++v,rest,hpair,heq,hord,hrest,?_⟩
  simpa only [heq,hweight,List.reverse_append,he] using hit

#print axioms highRun_complete
end PairBits.CoreSearch
