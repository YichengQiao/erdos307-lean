import Erdos307.TailAudit.CRT

namespace TailCertificate

/-- This record stores a proof about the coefficients actually computed from
the listed primes. Its last field covers every natural tail simultaneously. -/
structure GridRow where
  id : Nat
  terms : List Nat
  d : Nat
  plus : Nat
  minus : Nat
  linked : terms.Nodup ∧ terms.prod = d ∧
    (terms.map (fun p => d / p)).sum + 2*d = plus ∧ plus = minus + 4*d
  excluded : ∀ q, ¬ NatTail plus minus d q

def fixedPrimes : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
  67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167]

end TailCertificate
