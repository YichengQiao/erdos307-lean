import Erdos307.PairAudit.LargeSector

namespace PairBits.CoreSearch.Numerical

def stateHigh (offset n cur sig : Nat) (picked : List Nat) :=
  highWalk tag largeTest (choices.drop offset) n cur sig picked

theorem largeBranch {offset n x cur sig : Nat} {picked : List Nat}
    (hx : choices.drop offset = x::choices.drop (offset+1))
    (yes : stateHigh (offset+1) n (cur+atom x) (sig ^^^ tag x) (x::picked)=true)
    (no : stateHigh (offset+1) (n+1) cur sig picked=true) :
    stateHigh offset (n+1) cur sig picked=true := by
  unfold stateHigh
  rw [hx,highWalk]
  split
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨yes,no⟩

end PairBits.CoreSearch.Numerical
