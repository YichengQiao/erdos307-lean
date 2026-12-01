import Erdos307.TailAudit.FastPratt
namespace TailCertificate.Batch
def PrimeList (l : List Nat) : Prop := ∀ p ∈ l, Nat.Prime p
theorem primeNil : PrimeList [] := by simp [PrimeList]
theorem primeCons {p : Nat} {l : List Nat} (h : Nat.Prime p) (hl : PrimeList l) : PrimeList (p::l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hm
  · exact h
  · exact hl _ hm
theorem primeAppend {l m : List Nat} (hl : PrimeList l) (hm : PrimeList m) : PrimeList (l++m) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (hl _) (hm _)
end TailCertificate.Batch
