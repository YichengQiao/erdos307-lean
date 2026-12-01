import Erdos307.PairAudit.Fast.G00
import Erdos307.PairAudit.Fast.G01
import Erdos307.PairAudit.Fast.G02
import Erdos307.PairAudit.Fast.G03
import Erdos307.PairAudit.Fast.G04
import Erdos307.PairAudit.Fast.G05
import Erdos307.PairAudit.Fast.G06
import Erdos307.PairAudit.Fast.G07
import Erdos307.PairAudit.Fast.G08
import Erdos307.PairAudit.Fast.G09
import Erdos307.PairAudit.Fast.G10
import Erdos307.PairAudit.Fast.G11
import Erdos307.PairAudit.Fast.G12
import Erdos307.PairAudit.Fast.G13
import Erdos307.PairAudit.Fast.G14
import Erdos307.PairAudit.Fast.G15
import Erdos307.PairAudit.Fast.G16
import Erdos307.PairAudit.Fast.G17
import Erdos307.PairAudit.Fast.G18
import Erdos307.PairAudit.Fast.G19
import Erdos307.PairAudit.Fast.G20
import Erdos307.PairAudit.Fast.G21
import Erdos307.PairAudit.Fast.G22
import Erdos307.PairAudit.Fast.G23
import Erdos307.PairAudit.Fast.G24
namespace PairBits.CoreSearch.Numerical
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem initial_eq : initial=forcedSmall := by decide +kernel
theorem choices_eq : choices=options := by
  unfold options
  rw [List.range_eq_range']
  change choices=part 0 1588
  rw [part_join 0 64 1524,primes0]
  rw [part_join 64 64 1460,primes1]
  rw [part_join 128 64 1396,primes2]
  rw [part_join 192 64 1332,primes3]
  rw [part_join 256 64 1268,primes4]
  rw [part_join 320 64 1204,primes5]
  rw [part_join 384 64 1140,primes6]
  rw [part_join 448 64 1076,primes7]
  rw [part_join 512 64 1012,primes8]
  rw [part_join 576 64 948,primes9]
  rw [part_join 640 64 884,primes10]
  rw [part_join 704 64 820,primes11]
  rw [part_join 768 64 756,primes12]
  rw [part_join 832 64 692,primes13]
  rw [part_join 896 64 628,primes14]
  rw [part_join 960 64 564,primes15]
  rw [part_join 1024 64 500,primes16]
  rw [part_join 1088 64 436,primes17]
  rw [part_join 1152 64 372,primes18]
  rw [part_join 1216 64 308,primes19]
  rw [part_join 1280 64 244,primes20]
  rw [part_join 1344 64 180,primes21]
  rw [part_join 1408 64 116,primes22]
  rw [part_join 1472 64 52,primes23]
  rw [primes24]
  rfl
private theorem tags (p : Nat) (h : p < 1588) : tag p=signature Fixed.heads p := by
  have hi : p/64 < 25 := by omega
  have hb : 64*(p/64) ≤ p ∧ p < 64*(p/64)+64 := by omega
  generalize he : p/64 = t at hi hb
  interval_cases t
  · exact valid_at tags0 (by omega) (by omega)
  · exact valid_at tags1 (by omega) (by omega)
  · exact valid_at tags2 (by omega) (by omega)
  · exact valid_at tags3 (by omega) (by omega)
  · exact valid_at tags4 (by omega) (by omega)
  · exact valid_at tags5 (by omega) (by omega)
  · exact valid_at tags6 (by omega) (by omega)
  · exact valid_at tags7 (by omega) (by omega)
  · exact valid_at tags8 (by omega) (by omega)
  · exact valid_at tags9 (by omega) (by omega)
  · exact valid_at tags10 (by omega) (by omega)
  · exact valid_at tags11 (by omega) (by omega)
  · exact valid_at tags12 (by omega) (by omega)
  · exact valid_at tags13 (by omega) (by omega)
  · exact valid_at tags14 (by omega) (by omega)
  · exact valid_at tags15 (by omega) (by omega)
  · exact valid_at tags16 (by omega) (by omega)
  · exact valid_at tags17 (by omega) (by omega)
  · exact valid_at tags18 (by omega) (by omega)
  · exact valid_at tags19 (by omega) (by omega)
  · exact valid_at tags20 (by omega) (by omega)
  · exact valid_at tags21 (by omega) (by omega)
  · exact valid_at tags22 (by omega) (by omega)
  · exact valid_at tags23 (by omega) (by omega)
  · exact valid_at tags24 (by omega) (by omega)


theorem tag_eq : tag=tagOf heads := by
  funext p
  rw [show tag p=signature Fixed.heads p by
    by_cases h : p < 1588
    · exact tags p h
    · simp [tag,h]]
  exact signature_eq Fixed.heads (List.all_eq_true.mp Fixed.head_checks) p

def execute (test : Leaf) :=
  walk tag test choices 31 (isum initial) (initial.foldl (fun k p => k ^^^ tag p) 0) initial.reverse

theorem execute_eq (test : Leaf) : execute test=run (tagOf heads) test := by
  unfold execute run
  rw [tag_eq,initial_eq,choices_eq]

#print axioms execute_eq
end PairBits.CoreSearch.Numerical
