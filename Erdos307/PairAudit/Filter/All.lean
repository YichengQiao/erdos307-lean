import Erdos307.PairAudit.Projection.All
import Erdos307.PairAudit.Filter.G00
import Erdos307.PairAudit.Filter.G01
import Erdos307.PairAudit.Filter.G02
import Erdos307.PairAudit.Filter.G03
import Erdos307.PairAudit.Filter.G04
import Erdos307.PairAudit.Filter.G05
import Erdos307.PairAudit.Filter.G06
import Erdos307.PairAudit.Filter.G07
import Erdos307.PairAudit.Filter.G08
import Erdos307.PairAudit.Filter.G09
import Erdos307.PairAudit.Filter.G10
import Erdos307.PairAudit.Filter.G11
import Erdos307.PairAudit.Filter.G12
import Erdos307.PairAudit.Filter.G13
import Erdos307.PairAudit.Filter.G14
import Erdos307.PairAudit.Filter.G15

namespace PairBits.Filter
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem all_flags {i : Nat} (hi : i<Projection.table.signatures.length) :
    possible (Projection.table.signatures.atIndex i)=true := by
  have h : ∀ g<16,slice (g*1782) 1782=true := by
    intro g hg
    interval_cases g
    · exact g00
    · exact g01
    · exact g02
    · exact g03
    · exact g04
    · exact g05
    · exact g06
    · exact g07
    · exact g08
    · exact g09
    · exact g10
    · exact g11
    · exact g12
    · exact g13
    · exact g14
    · exact g15
  rw [Projection.signature_count] at hi
  have hl := List.all_eq_true.mp (h (i/1782) (by omega)) (i%1782)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : i/1782*1782+i%1782=i := by omega
  simpa only [he] using hl

def inspect (tag : Nat) (accept : Nat → Nat → Bool) : Bool :=
  if possible tag then Projection.inspect tag accept else true

theorem inspect_sound {r m tag : Nat} (hr : r.Prime) (hm : m.Prime) (hr0 : 277≤r)
    (hr1 : r≤1587) (hrm : r<m) (hm1 : m≤2000)
    (ht : code (Fixed.heads.map Char.p) (fun p => negative p r) ^^^
      code (Fixed.heads.map Char.p) (fun p => negative p m)=tag)
    {accept : Nat → Nat → Bool} (h : inspect tag accept=true) : accept r m=true := by
  obtain ⟨i,hi,hs,_⟩ := Projection.table_complete (h := Fixed.heads) (t := Projection.table)
    (fun x hx => List.all_eq_true.mp Projection.all_primes x (List.mem_range.mpr hx))
    (fun _ hi => Projection.rows hi) hr hm hr0 hr1 hrm hm1
  rw [signature_eq Fixed.heads (List.all_eq_true.mp Fixed.head_checks),
    signature_eq Fixed.heads (List.all_eq_true.mp Fixed.head_checks),ht] at hs
  have hf := all_flags hi
  rw [hs] at hf
  exact Projection.inspect_sound hr hm hr0 hr1 hrm hm1 ht (by simpa [inspect,hf] using h)

#print axioms all_flags
#print axioms inspect_sound

end PairBits.Filter
