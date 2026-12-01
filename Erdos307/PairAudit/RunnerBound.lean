import Erdos307.PairAudit.ForcedCore

namespace PairBits.Global
open Erdos307 Finset

/-- All cores in a 60-prime support of mass at least two fit within the
finite prime list through 1587 used by the independent character search. -/
theorem runner_up_le {U : Finset Nat} (hU : ∀ p ∈ U, p.Prime)
    (hc : U.card = 60) (h2 : 2 ≤ mass U) {r m : Nat}
    (hm : m ∈ U) (hr : r ∈ U.erase m) (hrm : r < m) : r ≤ 1587 := by
  by_contra! hh
  have hc' : ((U.erase m).erase r).card = 58 := by
    rw [card_erase_of_mem hr,card_erase_of_mem hm,hc]
  have h := recipSum_le_first_primes (U := (U.erase m).erase r)
    (fun x hx => hU x (mem_of_mem_erase (mem_of_mem_erase hx)))
  rw [hc',sum_first58] at h
  have hsum : mass ((U.erase m).erase r) ≤ (N58 : ℚ)/P58 := h
  have hbound : (N58 : ℚ)/P58 + 2*(1588 : ℚ)⁻¹ < 2 := by
    unfold N58 P58
    norm_num
  have hr' := inv_cast_le (by decide : 0 < 1588) (show 1588 ≤ r by omega)
  have hm' := inv_cast_le (by decide : 0 < 1588) (show 1588 ≤ m by omega)
  have h1 := mass_erase hm
  have h0 := mass_erase hr
  linarith

#print axioms runner_up_le
end PairBits.Global
