import Erdos307.PairAudit.Signature

namespace PairBits.Low
open PairBits.Dictionary

structure Char where
  p : Nat
  bits : Nat
deriving Inhabited

def charOK (a : Char) : Bool :=
  decide (0 < a.p) && (List.range a.p).all (fun i => decide (a.bits.testBit i = negative a.p i))

def signature (heads : List Char) (m : Nat) : Nat :=
  heads.foldr (fun a rest => Nat.bit (a.bits.testBit (m%a.p)) rest) 0

theorem signature_eq (hs : List Char) (h : ∀ a ∈ hs, charOK a = true) (m : Nat) :
    signature hs m = code (hs.map Char.p) (fun p => negative p m) := by
  induction hs with
  | nil => rfl
  | cons a hs ih =>
    have ⟨hp,hv⟩ := Bool.and_eq_true_iff.mp (h a (List.mem_cons_self ..))
    have hbit := of_decide_eq_true (List.all_eq_true.mp hv (m%a.p)
      (List.mem_range.mpr (Nat.mod_lt m (of_decide_eq_true hp))))
    have hbit' : a.bits.testBit (m%a.p) = negative a.p m := by simpa [negative] using hbit
    change Nat.bit _ (signature hs m) = Nat.bit _ (code (hs.map Char.p) _)
    rw [hbit', ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

inductive WordTree where
  | tip (value : Nat)
  | fork (even odd : WordTree)

def WordTree.read : WordTree → Nat → Nat
  | .tip v, _ => v
  | .fork even odd, i => if i%2=0 then even.read (i/2) else odd.read (i/2)

/-- Small fixed-width cells in a binary tree of words. Each tested lookup
follows one branch per bit of the word index. -/
structure Packed where
  length : Nat
  bits : Nat
  perWord : Nat
  words : WordTree

def Packed.atIndex (s : Packed) (i : Nat) : Nat :=
  ((s.words.read (i/s.perWord)) >>> ((i%s.perWord)*s.bits)) % (2^s.bits)

def stride : Nat := 262144
def key (s m : Nat) : Nat := s*stride+m

def accounted (hs : List Char) (ranks keys : Packed) (t : Nat) : Bool :=
  let m := 2*t+1
  let rank := ranks.atIndex t
  if rank < hs.length then
    decide (m % hs[rank]!.p = 0)
  else
    let k := rank - hs.length
    decide (k < keys.length ∧ keys.atIndex k = key (signature hs m) m)

theorem accounted_sound {hs : List Char} {ranks keys : Packed} {t : Nat}
    (hr : accounted hs ranks keys t = true) (hu : ∀ p ∈ hs, ¬p.p ∣ 2*t+1) :
    ∃ i < keys.length, keys.atIndex i = key (signature hs (2*t+1)) (2*t+1) := by
  unfold accounted at hr
  dsimp only at hr
  split at hr
  · rename_i hlt
    have hh := hu (hs[ranks.atIndex t]) (List.getElem_mem hlt)
    rw [getElem!_pos hs _ hlt] at hr
    exact (hh (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hr))).elim
  · exact ⟨_, of_decide_eq_true hr⟩

def rangeOK (hs : List Char) (ranks keys : Packed) (lo count : Nat) : Bool :=
  (List.range count).all (fun j => accounted hs ranks keys (lo+j))

theorem range_at {hs : List Char} {ranks keys : Packed} {lo count t : Nat}
    (h : rangeOK hs ranks keys lo count = true) (hl : lo ≤ t) (hu : t < lo+count) :
    accounted hs ranks keys t = true := by
  have a := List.all_eq_true.mp h (t-lo) (List.mem_range.mpr (show t-lo < count by omega))
  simpa [Nat.add_sub_of_le hl] using a

end PairBits.Low
