import Frame5.Core
import Frame5.Pb6bc077d6675a7c8
import Frame5.Pa818957b3a1f9857
import Frame5.P2a1b79c0e5ebb7bd
import Frame5.P0c335e7a25a43a03
import Frame5.Pbc1182a705bf05a0
import Frame5.P38d326a95107348a
import Frame5.P4ece5d114bd725e2

namespace Erdos307.Next61.FrameFive
open Finset Scenario283 Frame283 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def fs : List TailCertificate.Factor := [⟨487933595522731419612554284932916736678203630317041, 40299969190490469891150605294393122549412560839354, 354031133633698126223771579286160492679784762302914⟩,
    ⟨3355161821256644592331627667, 1710507360033367422789478160, 1716099394278278425179186847⟩,
    ⟨15752568519517, 6869666504934, 9879818073550⟩,
    ⟨12676694772767, 11623238493240, 5549168149183⟩,
    ⟨90709, 55048, 15503⟩,
    ⟨4973, 529, 4073⟩,
    ⟨757, 366, 1⟩]

private theorem primes : ∀ f ∈ fs, f.p.Prime :=
  List.forall_mem_cons.mpr ⟨TailCertificate.WF487933595522731419612554284932916736678203630317041.prime_487933595522731419612554284932916736678203630317041, List.forall_mem_cons.mpr ⟨TailCertificate.WF3355161821256644592331627667.prime_3355161821256644592331627667, List.forall_mem_cons.mpr ⟨TailCertificate.WF15752568519517.prime_15752568519517, List.forall_mem_cons.mpr ⟨TailCertificate.WF12676694772767.prime_12676694772767, List.forall_mem_cons.mpr ⟨TailCertificate.WF90709.prime_90709, List.forall_mem_cons.mpr ⟨TailCertificate.WF4973.prime_4973, List.forall_mem_cons.mpr ⟨TailCertificate.WF757.prime_757, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

theorem row311 : excluded 311 :=
  fun v => sievePlus (A:=big 311) (B:=little 311) (d:=product 311) (fs:=fs) primes
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v

end Erdos307.Next61.FrameFive

