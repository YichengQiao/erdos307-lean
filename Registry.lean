import Erdos307.TailInversion.Progress3698

open Erdos307 Erdos307.TwoDomain
private def dumpRegistry3698 : IO Unit := do
  let total := Std.HashSet.ofList TailCertificate.GPU12Families.First3593.bases
  let old := Std.HashSet.ofList Residual3593.tails
  let killed := Std.HashSet.ofList Progress3698.closed
  let remain := Std.HashSet.ofList Progress3698.rest
  let bit (b : Bool) := if b then "1" else "0"
  let mut lines : Array String := #[]
  for h : i in [0:survivorPools.length] do
    let v := survivorPools[i]
    let flags := bit (total.contains v) ++ bit (old.contains v) ++ bit (killed.contains v) ++ bit (remain.contains v)
    let primes := String.intercalate "," ((forced39++v).map toString)
    lines := lines.push ("REG\t"++toString (i+1)++"\t"++flags++"\t"++primes)
  IO.println (String.intercalate "\n" lines.toList)

#eval dumpRegistry3698
