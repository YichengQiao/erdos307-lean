import Erdos307.FactorAudit.Pinned
import Erdos307.Sixty
import Mathlib.Data.List.Sort

namespace TailCertificate.UpstreamValidity
open Erdos307
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def primeMask : Nat := 0x800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
private def allowed (p : Nat) := decide (p < 788) && primeMask.testBit p
private theorem mask_ok : (List.range 788).all (fun p => !primeMask.testBit p || decide p.Prime) = true := by decide +kernel
private def good (v : List Nat) : Bool :=
  (forced39++v).all allowed && decide ((forced39++v).IsChain (· < ·) ∧ (forced39++v).length=59)
private def block (c : Nat × Nat) := (unpackPools c.2 c.1).all good
private theorem c0 : block survivorChunks[0]! = true := by decide +kernel
private theorem c1 : block survivorChunks[1]! = true := by decide +kernel
private theorem c2 : block survivorChunks[2]! = true := by decide +kernel
private theorem c3 : block survivorChunks[3]! = true := by decide +kernel
private theorem c4 : block survivorChunks[4]! = true := by decide +kernel
private theorem c5 : block survivorChunks[5]! = true := by decide +kernel
private theorem c6 : block survivorChunks[6]! = true := by decide +kernel
private theorem c7 : block survivorChunks[7]! = true := by decide +kernel
private theorem ok : survivorChunks.all block = true := by
  change (block survivorChunks[0]! && (block survivorChunks[1]! && (block survivorChunks[2]! &&
    (block survivorChunks[3]! && (block survivorChunks[4]! && (block survivorChunks[5]! &&
    (block survivorChunks[6]! && (block survivorChunks[7]! && true))))))))=true
  simp only [c0,c1,c2,c3,c4,c5,c6,c7,Bool.true_and]

private theorem of_mem {v : List Nat} (hv : v ∈ survivorPools) : good v = true := by
  obtain ⟨c,hc,hv⟩ := List.mem_flatMap.mp hv
  exact List.all_eq_true.mp (List.all_eq_true.mp ok c hc) v hv

theorem primes {v : List Nat} (hv : v ∈ survivorPools) {p : Nat} (hp : p ∈ (forced39++v).toFinset) : p.Prime := by
  have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (of_mem hv)).1 p (List.mem_toFinset.mp hp)
  obtain ⟨hb,hbit⟩ := Bool.and_eq_true_iff.mp hh
  have hm := List.all_eq_true.mp mask_ok p (List.mem_range.mpr (of_decide_eq_true hb))
  simpa [hbit] using hm

theorem canonical {v : List Nat} (hv : v ∈ survivorPools) :
    (forced39++v).Pairwise (· < ·) ∧ (forced39++v).length=59 := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp (of_mem hv)).2
  exact ⟨List.isChain_iff_pairwise.mp h.1,h.2⟩

theorem support_card {v : List Nat} (hv : v ∈ survivorPools) : (forced39++v).toFinset.card=59 :=
  (List.toFinset_card_of_nodup (canonical hv).1.nodup).trans (canonical hv).2

#print axioms primes
#print axioms canonical
#print axioms support_card
end TailCertificate.UpstreamValidity
