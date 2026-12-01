import Erdos307.PairAudit.Projection.O00
import Erdos307.PairAudit.Projection.O01
import Erdos307.PairAudit.Projection.O02
import Erdos307.PairAudit.Projection.O03
import Erdos307.PairAudit.Projection.O04
import Erdos307.PairAudit.Projection.O05
import Erdos307.PairAudit.Projection.O06
import Erdos307.PairAudit.Projection.O07
import Erdos307.PairAudit.Projection.O08
import Erdos307.PairAudit.Projection.O09
import Erdos307.PairAudit.Projection.O10
import Erdos307.PairAudit.Projection.O11
import Erdos307.PairAudit.Projection.O12
import Erdos307.PairAudit.Projection.O13
import Erdos307.PairAudit.Projection.O14
import Erdos307.PairAudit.Projection.O15
import Erdos307.PairAudit.Projection.PrimeChecks
import Erdos307.PairAudit.Projection.G00
import Erdos307.PairAudit.Projection.G01
import Erdos307.PairAudit.Projection.G02
import Erdos307.PairAudit.Projection.G03
import Erdos307.PairAudit.Projection.G04
import Erdos307.PairAudit.Projection.G05
import Erdos307.PairAudit.Projection.G06
import Erdos307.PairAudit.Projection.G07
import Erdos307.PairAudit.Projection.G08
import Erdos307.PairAudit.Projection.G09
import Erdos307.PairAudit.Projection.G10
import Erdos307.PairAudit.Projection.G11
import Erdos307.PairAudit.Projection.G12
import Erdos307.PairAudit.Projection.G13
import Erdos307.PairAudit.Projection.G14
import Erdos307.PairAudit.Projection.G15

namespace PairBits.Projection
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem rows {i : Nat} (hi : i < table.primes.length) : rowOK table i=true := by
  have hh : ∀ g < 16, rowsOK table (g*16) 16=true := by
    intro g hg
    interval_cases g
    · exact group00
    · exact group01
    · exact group02
    · exact group03
    · exact group04
    · exact group05
    · exact group06
    · exact group07
    · exact group08
    · exact group09
    · exact group10
    · exact group11
    · exact group12
    · exact group13
    · exact group14
    · exact group15
  rw [prime_count] at hi
  exact row_at (hh (i/16) (by omega)) (by omega) (by omega)

theorem ordered : increasing table.signatures = true := by
  have checks : ∀ g < 16, (List.range 1782).all (fun j => let i := g*1782+j
      decide (28511 ≤ i ∨ table.signatures.atIndex i < table.signatures.atIndex (i+1))) = true := by
    intro g hg
    interval_cases g
    · exact sorted00
    · exact sorted01
    · exact sorted02
    · exact sorted03
    · exact sorted04
    · exact sorted05
    · exact sorted06
    · exact sorted07
    · exact sorted08
    · exact sorted09
    · exact sorted10
    · exact sorted11
    · exact sorted12
    · exact sorted13
    · exact sorted14
    · exact sorted15
  apply List.all_eq_true.mpr
  intro i hi
  have bound := List.mem_range.mp hi
  rw [signature_count] at bound
  have hr := of_decide_eq_true (List.all_eq_true.mp (checks (i/1782) (by omega)) (i%1782)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have he : i/1782*1782+i%1782=i := by omega
  rw [he] at hr
  exact decide_eq_true (hr.resolve_left (by omega))

def inspect := inspectTable table

/-- Its 26-bit signature completely determines the two primes in this range,
and the validator passes them to the supplied callback. -/
theorem inspect_sound {r m tag : Nat} (hr : r.Prime) (hm : m.Prime) (hr0 : 277 ≤ r)
    (hr1 : r ≤ 1587) (hrm : r < m) (hm1 : m ≤ 2000)
    (ht : code (Fixed.heads.map Char.p) (fun p => negative p r) ^^^
      code (Fixed.heads.map Char.p) (fun p => negative p m) = tag)
    {accept : Nat → Nat → Bool} (h : inspect tag accept = true) : accept r m = true := by
  have e := table_complete (h := Fixed.heads) (t := table)
    (fun x hx => List.all_eq_true.mp all_primes x (List.mem_range.mpr hx))
    (fun _ hi => rows hi) hr hm hr0 hr1 hrm hm1
  rw [signature_eq Fixed.heads (List.all_eq_true.mp Fixed.head_checks),
      signature_eq Fixed.heads (List.all_eq_true.mp Fixed.head_checks),ht] at e
  exact inspectTable_sound ordered e (by omega) h

#print axioms inspect_sound
end PairBits.Projection
