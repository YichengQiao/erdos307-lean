import Erdos307.TailAudit.Prime261
import Erdos307.TailAudit.Row261.Root0
import Erdos307.TailAudit.Row261.Root1
import Erdos307.TailAudit.Row261.Root2
import Erdos307.TailAudit.Row261.Root3

namespace TailCertificate.Row261
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private theorem primes : ∀ f ∈ fs, f.p.Prime := by
  intro f hf
  simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · norm_num
  · exact row261Prime

theorem all_tails (q : Nat) : ¬ NatTail plus minus d q := by
  rintro ⟨x,y,hx,he,hy⟩
  have hclass := assemble_complete primes assembled y
  rw [modulus] at hclass
  have hroot := List.all_eq_true.mp class_list _ (hclass (square_residue (dvd_refl minus) hy))
  have hall : ∀ r ∈ roots, ∀ j < 10, block minus plus d cap minus r (j*512) 512 = true := by
    intro r hr j hj
    change r ∈ [r0,r1,r2,r3] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact List.all_eq_true.mp blocks0 j (List.mem_range.mpr hj)
    · exact List.all_eq_true.mp blocks1 j (List.mem_range.mpr hj)
    · exact List.all_eq_true.mp blocks2 j (List.mem_range.mpr hj)
    · exact List.all_eq_true.mp blocks3 j (List.mem_range.mpr hj)
  exact blocks_grid (by decide : 0<minus) (by decide : 0<minus) (by decide : 0<512)
    covers tables_sound hall (other_lt hx he hy cap_sq) (of_decide_eq_true hroot) hy he

end TailCertificate.Row261
