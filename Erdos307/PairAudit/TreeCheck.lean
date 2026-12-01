import Erdos307.PairAudit.SmallSector

namespace PairBits.CoreSearch.Numerical

def state (offset n cur sig : Nat) (picked : List Nat) :=
  walk tag smallTest (choices.drop offset) n cur sig picked

theorem branch {offset n x cur sig : Nat} {picked : List Nat}
    (hx : choices.drop offset = x::choices.drop (offset+1))
    (yes : state (offset+1) n (cur+atom x) (sig ^^^ tag x) (x::picked)=true)
    (no : state (offset+1) (n+1) cur sig picked=true) :
    state offset (n+1) cur sig picked=true := by
  unfold state
  rw [hx,walk]
  split
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨yes,no⟩

end PairBits.CoreSearch.Numerical
