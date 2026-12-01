import Erdos307.PairAudit.High.FastCore

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
def es : List Entry := [⟨⟨3,0x4⟩,0x1,0x4,15⟩,⟨⟨5,0xc⟩,0x11,0xa,14⟩,⟨⟨7,0x68⟩,0x31,0x46,14⟩,⟨⟨11,0x5c4⟩,0x97,0x748,13⟩,⟨⟨13,0x9e4⟩,0x1913,0x6ac,13⟩,⟨⟨17,0x5ce8⟩,0x116d1,0xe82e,12⟩,⟨⟨19,0x4f50c⟩,0x2193d,0x5e4c2,12⟩,⟨⟨23,0x7acca0⟩,0x1af053,0x6507ac,12⟩,⟨⟨29,0xc2edd0c⟩,0x1743185d,0x8bca7a2,12⟩,⟨⟨31,0x6de2b848⟩,0x23db121d,0x5c246de2,12⟩,⟨⟨37,0x9a1dee164⟩,0x1b8591343b,0x47a6acbc4,11⟩,⟨⟨41,0x4c7d4af8c8⟩,0x150736d9c15,0xaf8c8263ea,11⟩,⟨⟨43,0x4a77c5c11ac⟩,0x38235929df1,0x47dca4d620e,11⟩,⟨⟨47,0x7bcae4d8ac20⟩,0x13a9ef04351b,0x6c56107bcae4,11⟩,⟨⟨53,0xd228fccfc512c⟩,0x13f144b1a451f9,0xc0ebb4a5bae06,11⟩,⟨⟨59,0x5d49de7c1846d44⟩,0x308da89752779f,0x7cf725748ad8860,11⟩,⟨⟨61,0x8ec196bf5a60dc4⟩,0x1d69837111d832d7,0x2967c8eae27cd28,11⟩,⟨⟨67,0x4a63d7e45d81439ac⟩,0x3b0287359298f5f91,0x44fd78ca4d670a06e,10⟩,⟨⟨71,0x7ee9b8d68e94e26880⟩,0xb58ecbbf011647297,0x74a7134407ee9b8d68,10⟩,⟨⟨73,0x14dd38bd86f472eca0⟩,0x190b8d135ef59163a13,0x6f472eca00a6e9c5ec,10⟩,⟨⟨79,0x6cf4bf618aae7902d0c8⟩,0x28c37e979b130b409e75,0x573c8168646cf4bf618a,10⟩,⟨⟨83,0x5978c57f4ec8d015ce164⟩,0x11a02b9c2c965e315fd3b,0x6e5fd463d349a1cea02c4,10⟩,⟨⟨89,0x4c3c46fd594a6afd88f0c8⟩,0x159502770f36d9e1dc81535,0xa6afd88f0c8261e237eaca,10⟩,⟨⟨97,0x149d74b89f9867e474bae4a0⟩,0x1981b8b451b5ef5b145a3b033,0x67e474bae4a00a4eba5c4fcc,10⟩,⟨⟨101,0xc6e480f2cfaad57cd3c049d8c⟩,0x155f34f01276318dc901e59f55,0xaa0cb0fed89ca7236fe1a60aa,10⟩,⟨⟨103,0x69c7f16eea4269bda889701c68⟩,0x3212bbb47f1cb16380e9115bd9,0x4ded444b80e3469c7f16eea426,10⟩]

theorem chars_eq : es.map Entry.c=Fixed.heads := rfl
theorem entry_facts : es.all (fun e => good e && decide (1<e.c.p ∧ e.c.p≤103))=true := by decide +kernel
def segment (r : Row) (start count : Nat) : Bool :=
  (List.range count).all (fun j => checkBlock es r (start+j))
theorem span_of_segment {r : Row} {l n : Nat} (h : segment r l n=true) :
    Span (fun i => checkBlock es r i=true) l (l+n) := by
  intro i hl hi
  have h' := List.all_eq_true.mp h (i-l) (List.mem_range.mpr (show i-l<n by omega))
  simpa [Nat.add_sub_of_le hl] using h'
def covered (i : Nat) := Span (fun j => checkBlock es (row i) j=true) 0 (blockCount (row i))

end PairBits.High.Registry.Fast
