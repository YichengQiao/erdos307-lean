import Erdos307.PairAudit.LowBounds

namespace PairBits.Projection
open PairBits.Low

/-- Reverse indexes let the checker establish completeness without trusting sorting. -/
structure Tables where
  primes : Packed
  tags : Packed
  primeRanks : Packed
  pairRanks : Packed
  signatures : Packed
  tails : Packed
  offsets : Packed

def primeOK (h : List Low.Char) (t : Tables) (x : Nat) : Bool :=
  let i := t.primeRanks.atIndex x
  if x<277 then true else
    if i < t.primes.length then decide (t.primes.atIndex i = x ∧ t.tags.atIndex i = signature h x)
    else let d := i-t.primes.length
         decide (1<d ∧ d<x ∧ x%d=0)

theorem prime_found {h : List Low.Char} {t : Tables} {x : Nat}
    (hx : x.Prime) (hl : 277 ≤ x) (hc : primeOK h t x = true) :
    let i := t.primeRanks.atIndex x
    i<t.primes.length ∧ t.primes.atIndex i=x ∧ t.tags.atIndex i=signature h x := by
  simp only [primeOK,if_neg (Nat.not_lt.mpr hl)] at hc
  split at hc
  · rename_i hi
    exact ⟨hi,of_decide_eq_true hc⟩
  · obtain ⟨h1,h2,h3⟩ := of_decide_eq_true hc
    rcases (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero h3) with he | he <;> omega

def pairOK (t : Tables) (i j : Nat) : Bool :=
  let r := t.primes.atIndex i
  let m := t.primes.atIndex j
  let k := t.pairRanks.atIndex (i*t.primes.length+j)
  if r ≤ 1587 ∧ r < m then decide
    (k<t.signatures.length ∧ t.signatures.atIndex k = t.tags.atIndex i ^^^ t.tags.atIndex j ∧
      t.tails.atIndex k = r*2048+m)
  else true

def rowOK (t : Tables) (i : Nat) : Bool :=
  if i < t.primes.length then (List.range t.primes.length).all (pairOK t i) else true

def rowsOK (t : Tables) (lo n : Nat) : Bool :=
  (List.range n).all (fun j => rowOK t (lo+j))

theorem row_at {t : Tables} {lo n i : Nat} (h : rowsOK t lo n = true)
    (hl : lo ≤ i) (hu : i < lo+n) : rowOK t i = true := by
  have hh := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (show i-lo<n by omega))
  simpa [Nat.add_sub_of_le hl] using hh

theorem table_complete {h : List Low.Char} {t : Tables}
    (primeChecks : ∀ x < 2001, primeOK h t x = true)
    (rowChecks : ∀ i < t.primes.length, rowOK t i = true)
    {r m : Nat} (hr : r.Prime) (hm : m.Prime) (hr0 : 277 ≤ r) (hr1 : r ≤ 1587)
    (hrm : r < m) (hm1 : m ≤ 2000) :
    ∃ k < t.signatures.length, t.signatures.atIndex k = signature h r ^^^ signature h m ∧
      t.tails.atIndex k = r*2048+m := by
  have ir := prime_found hr hr0 (primeChecks r (by omega))
  have im := prime_found hm (by omega) (primeChecks m (by omega))
  have row := rowChecks _ ir.1
  rw [rowOK,if_pos ir.1] at row
  have hpair := List.all_eq_true.mp row _ (List.mem_range.mpr im.1)
  simp only [pairOK,ir.2.1,im.2.1,hr1,hrm,and_self,if_true,decide_eq_true_eq,
    ir.2.2,im.2.2] at hpair
  exact ⟨_,hpair⟩

theorem same_index {t : Packed} (ordered : increasing t = true) {i j : Nat}
    (hi : i < t.length) (hj : j < t.length) (he : t.atIndex i=t.atIndex j) : i=j := by
  have strict {a b : Nat} (h : a < b) (hb : b < t.length) : t.atIndex a < t.atIndex b := by
    have hstep := of_decide_eq_true (List.all_eq_true.mp ordered a (List.mem_range.mpr
      (show a<t.length-1 by omega)))
    exact lt_of_lt_of_le hstep (at_mono ordered (show a+1 ≤ b by omega) hb)
  by_contra ne
  rcases lt_or_gt_of_ne ne with hn | hn
  · exact (strict hn hj).ne he
  · exact (strict hn hi).ne he.symm

def inspectTable (t : Tables) (tag : Nat) (accept : Nat → Nat → Bool) : Bool :=
  let bin := tag/4096
  let lo := t.offsets.atIndex bin
  let hi := t.offsets.atIndex (bin+1)
  let k := lowerBound t.signatures tag ((hi-lo).log2+2) lo hi
  if gap t.signatures tag tag k then true else
    decide (k < t.signatures.length ∧ t.signatures.atIndex k = tag) &&
    accept (t.tails.atIndex k / 2048) (t.tails.atIndex k % 2048)

theorem inspectTable_sound {t : Tables} (sorted : increasing t.signatures = true)
    {tag r m : Nat} {accept : Nat → Nat → Bool}
    (hentry : ∃ i < t.signatures.length, t.signatures.atIndex i=tag ∧ t.tails.atIndex i=r*2048+m)
    (hm : m < 2048) (hc : inspectTable t tag accept = true) : accept r m = true := by
  obtain ⟨i,hi,hkey,hpair⟩ := hentry
  unfold inspectTable at hc
  dsimp only at hc
  split at hc
  · rename_i hg
    exact (gap_sound sorted hg hi ⟨hkey.ge,hkey.le⟩).elim
  · obtain ⟨hindex,hvalid⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hk,hs⟩ := of_decide_eq_true hindex
    have same := same_index sorted hi hk (hkey.trans hs.symm)
    rw [←same,hpair] at hvalid
    have hd : (r*2048+m)/2048=r := by omega
    have hm' : (r*2048+m)%2048=m := by omega
    simpa only [hd,hm'] using hvalid

end PairBits.Projection
