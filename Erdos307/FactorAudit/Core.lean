import Erdos307.JacobiAlg

namespace NewFactor
open Erdos307
structure Row where
  id : Nat
  pool : List Nat
  d : Nat
  a : Nat
  b : Nat
  plus : Bool
  divisor : Nat

def forced : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
  71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167]
def Row.terms (r : Row) := forced ++ r.pool
def Row.base (r : Row) : Finset Nat := r.terms.toFinset
def Row.coeff (r : Row) : Nat := if r.plus then r.a else r.b
def Row.ok (r : Row) : Bool := killCheck r.coeff r.d r.divisor 1500
def Row.link (r : Row) : Bool :=
  let n := (r.terms.map fun p => r.d / p).sum
  decide (r.terms.Nodup ∧ r.terms.prod = r.d ∧ n + 2*r.d = r.a ∧ r.a = r.b + 4*r.d)
theorem no_int_root {r : Row} (h : r.ok = true) (q x : Int) : x^2 ≠ (r.coeff:Int)*q+r.d :=
  killCheck_sound h x q
end NewFactor
