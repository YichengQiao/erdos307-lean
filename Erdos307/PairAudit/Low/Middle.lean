import Erdos307.PairAudit.Low.Lookup
import Erdos307.PairAudit.Low.Dir.Data

namespace PairBits.Low.Fixed
open PairBits.Dictionary

def inside (s : Packed) (lo hi l u : Nat) (accept : Nat → Bool) : Bool :=
  decide (l≤s.length ∧ (l=0 ∨ s.atIndex (l-1)<lo) ∧ u≤s.length ∧ (u=s.length ∨ hi<s.atIndex u)) &&
  (List.range (u-l)).all (fun j => accept (s.atIndex (l+j)%stride))

theorem inside_sound {s : Packed} {lo hi l u i : Nat} {accept : Nat → Bool}
    (hs : increasing s=true) (hi' : i<s.length) (hlo : lo≤s.atIndex i) (hhi : s.atIndex i≤hi)
    (h : inside s lo hi l u accept=true) : accept (s.atIndex i%stride)=true := by
  obtain ⟨hb,hall⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl,hle,hu,hue⟩ := of_decide_eq_true hb
  have hleft : l ≤ i := by
    by_contra! hh
    have he := at_mono hs (show i≤l-1 by omega) (show l-1<s.length by omega)
    omega
  have hright : i<u := by
    by_contra! hh
    have he := at_mono hs hh hi'
    omega
  have hit := List.all_eq_true.mp hall (i-l) (List.mem_range.mpr (show i-l<u-l by omega))
  simpa only [Nat.add_sub_of_le hleft] using hit

/-- Check the neighbors when the interval is empty and invoke `accept` on
every dictionary entry in a nonempty interval. The directory is a hint. -/
def inspectWindow (tag lower upper : Nat) (accept : Nat → Bool) : Bool :=
  let b := tag/4096
  let left := WindowDir.offsets.atIndex b
  let right := WindowDir.offsets.atIndex (b+1)
  let fuel := (right-left).log2+2
  let lo := key tag lower
  let hi := key tag upper
  let l := lowerBound keys lo fuel left right
  if gap keys lo hi l then true else
    let u := lowerBound keys (hi+1) fuel l right
    inside keys lo hi l u accept

theorem inspectWindow_sound {tag lower upper m : Nat} {accept : Nat → Bool} (hp : m.Prime)
    (hlarge : 2000<m) (hcap : m≤200000) (hlo : lower≤m) (hhi : m≤upper)
    (ht : code (heads.map Char.p) (fun p => negative p m)=tag)
    (h : inspectWindow tag lower upper accept=true) : accept m=true := by
  have facts : heads.all (fun a => decide (1<a.p ∧ a.p≤103))=true := by decide
  have hu (a : Char) (ha : a∈heads) : ¬a.p ∣ m := by
    intro hd
    obtain ⟨hs,hb⟩ := of_decide_eq_true (List.all_eq_true.mp facts a ha)
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  obtain ⟨i,hi,hk⟩ := complete (hp.odd_of_ne_two (by omega)) hcap hu
  rw [ht] at hk
  have h₁ : key tag lower ≤ keys.atIndex i := by rw [hk]; unfold key; omega
  have h₂ : keys.atIndex i ≤ key tag upper := by rw [hk]; unfold key; omega
  unfold inspectWindow at h
  dsimp only at h
  split at h
  · rename_i hgap
    exact (gap_sound ordered hgap hi ⟨h₁,h₂⟩).elim
  · have hit := inside_sound ordered hi h₁ h₂ h
    rw [hk] at hit
    have he : key tag m%stride=m := by unfold key stride; omega
    simpa only [he] using hit

#print axioms inspectWindow_sound
end PairBits.Low.Fixed
