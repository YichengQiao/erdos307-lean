import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576

theorem inspect_of_cover (all_covered : Span covered 0 746) {m cap tag : Nat} {accept : Nat → Bool}
    (hp : m.Prime) (hlo : 200001≤m) (hhi : m≤cap)
    (ht : code (Fixed.heads.map Char.p) (fun p => negative p m)=tag)
    (h : inspect tag cap accept=true) : accept m=true := by
  obtain ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hi,hkey,hupper⟩ := of_decide_eq_true hb
  have hf (e : Entry) (he : e∈es) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp entry_facts e he)
  have hc := all_covered _ (Nat.zero_le _) hi
  have eq := check_sound (hp.odd_of_ne_two (by omega)) hlo (hhi.trans hupper)
    (show signature (es.map Entry.c) m=_ by rw [chars_eq,signature_eq Fixed.heads (List.all_eq_true.mp Fixed.head_checks),ht,hkey])
    (fun e he => (hf e he).1) (fun e he hd => by
      obtain ⟨h1,h2⟩ := of_decide_eq_true (hf e he).2
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega)
    (fun j hj => hc j (Nat.zero_le _) hj)
  rw [Bool.or_eq_true] at ha
  rcases ha with hz | ok
  · have := beq_iff_eq.mp hz; omega
  · simpa only [eq] using ok

#print axioms inspect_of_cover

end PairBits.High.Registry.Fast
