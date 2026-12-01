import Erdos307.PairAudit.Projection.Data
namespace PairBits.Projection
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem sorted13 : (List.range 1782).all (fun j => let i := 23166+j
  decide (28511 ≤ i ∨ table.signatures.atIndex i < table.signatures.atIndex (i+1))) = true := by decide +kernel
end PairBits.Projection
