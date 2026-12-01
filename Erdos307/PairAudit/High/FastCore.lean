import Erdos307.LocalAudit.BitWheel
import Erdos307.PairAudit.High.RegistryData
import Erdos307.PairAudit.Low.Data

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary TailCertificate.BitWheel

def width : Nat := 65536

structure Entry where
  c : Low.Char
  pos : Nat
  neg : Nat
  depth : Nat

def Entry.base (e : Entry) (s : Bool) := if s then e.neg else e.pos

def good (e : Entry) : Bool :=
  decide (0 < e.c.p ∧ width+e.c.p ≤ e.c.p*2^e.depth) &&
  (List.range e.c.p).all (fun t => let z := (2*t+1)%e.c.p
    z==0 || (e.base (e.c.bits.testBit z)).testBit t)

def slice (e : Entry) (s : Bool) (start : Nat) : Nat :=
  (expand (e.base s) e.c.p e.depth) >>> (start%e.c.p)

theorem slice_sound (e : Entry) {start j m : Nat} (hg : good e=true)
    (hj : j<width) (hm : m=2*(start+j)+1) (hu : m%e.c.p≠0) :
    (slice e (e.c.bits.testBit (m%e.c.p)) start).testBit j=true := by
  obtain ⟨hb,truth⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hp,hd⟩ := of_decide_eq_true hb
  let v := start%e.c.p+j
  have hv : v<e.c.p*2^e.depth := by have := Nat.mod_lt start hp; dsimp [v]; omega
  have hv' : v ≡ start+j [MOD e.c.p] := (Nat.mod_modEq _ _).add_right j
  have he : (2*(v%e.c.p)+1)%e.c.p=m%e.c.p := by
    rw [hm]; exact (((Nat.mod_modEq v e.c.p).trans hv').mul_left 2).add_right 1
  have h := List.all_eq_true.mp truth (v%e.c.p) (List.mem_range.mpr (Nat.mod_lt _ hp))
  change ((2*(v%e.c.p)+1)%e.c.p == 0 || _)=true at h
  rw [he] at h
  rw [Bool.or_eq_true] at h
  have hz := h.resolve_left (fun h0 => hu (beq_iff_eq.mp h0))
  rw [slice,Nat.testBit_shiftRight]
  exact expand_sound _ _ _ _ hp hv hz

def meet : List Entry → Nat → Nat → Nat → Nat
  | [], _, _, z => z
  | e::es, target, start, z => if z=0 then 0 else
      meet es (target/2) start (z &&& slice e (target.testBit 0) start)

theorem meet_sound (es : List Entry) {start j m : Nat} (hj : j<width) (hm : m=2*(start+j)+1)
    (hgood : ∀ e∈es,good e=true) (hu : ∀ e∈es,m%e.c.p≠0) (z : Nat) (hz : z.testBit j=true) :
    (meet es (signature (es.map Entry.c) m) start z).testBit j=true := by
  induction es generalizing z with
  | nil => exact hz
  | cons e es ih =>
    have h0 : z≠0 := by intro he; simp [he] at hz
    let s := signature (es.map Entry.c) m
    let b := e.c.bits.testBit (m%e.c.p)
    change (meet (e::es) (Nat.bit b s) start z).testBit j=true
    rw [meet,if_neg h0]
    have ht : (Nat.bit b s).testBit 0=b := by cases b <;> simp [Nat.bit]
    have hd : Nat.bit b s/2=s := by
      cases b with
      | false => simp [Nat.bit]
      | true => change (2*s+1)/2=s; omega
    rw [ht,hd]
    apply ih (fun a h => hgood a (by simp [h])) (fun a h => hu a (by simp [h]))
    rw [Nat.testBit_and,hz,slice_sound e (hgood e (by simp)) hj hm (hu e (by simp))]
    rfl

def checkBlock (es : List Entry) (r : Row) (i : Nat) : Bool :=
  let start := 100000+i*width
  let len := min width ((r.upper+1)/2-start)
  let z := meet es r.tag start ((1 <<< len)-1)
  z==0 || decide (r.expected%2=1 ∧ start≤r.expected/2 ∧ r.expected/2<start+len ∧
    z=1 <<< (r.expected/2-start))

def blockCount (r : Row) := ((r.upper+1)/2-100000+width-1)/width

theorem check_sound {es : List Entry} {r : Row} {m : Nat} (hm : Odd m) (hlo : 200001≤m)
    (hhi : m≤r.upper) (ht : signature (es.map Entry.c) m=r.tag)
    (hg : ∀ e∈es,good e=true) (hu : ∀ e∈es,m%e.c.p≠0)
    (hc : ∀ i<blockCount r, checkBlock es r i=true) : m=r.expected := by
  let i := (m/2-100000)/width
  let j := (m/2-100000)%width
  let start := 100000+i*width
  let len := min width ((r.upper+1)/2-start)
  have oddm := Nat.odd_iff.mp hm
  have hi : i<blockCount r := by dsimp [i,blockCount,width]; omega
  have hj : j<width := Nat.mod_lt _ (by decide)
  have hd : start+j=m/2 := by dsimp [i,j,start,width]; omega
  have he : m=2*(start+j)+1 := by omega
  have hlen : j<len := by dsimp [len]; omega
  have hb := meet_sound es hj he hg hu ((1 <<< len)-1) (by simpa [Nat.shiftLeft_eq] using hlen)
  rw [ht] at hb
  have h := hc i hi
  change (_ == 0 || decide (_ ∧ _ ∧ _ ∧ _))=true at h
  rw [Bool.or_eq_true] at h
  rcases h with hz | heq
  · rw [beq_iff_eq.mp hz] at hb; simp at hb
  · obtain ⟨hodd,hstart,_,heq⟩ := of_decide_eq_true heq
    rw [heq] at hb
    change (1 <<< (r.expected/2-start)).testBit j=true at hb
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at hb
    have hj' : r.expected/2-start=j := of_decide_eq_true hb
    omega

end PairBits.High.Registry.Fast
