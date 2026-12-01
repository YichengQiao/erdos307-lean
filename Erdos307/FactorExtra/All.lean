import Erdos307.FactorExtra.G000
import Erdos307.FactorExtra.G001
import Erdos307.FactorExtra.G002
import Erdos307.FactorExtra.G003
import Erdos307.FactorExtra.G004
import Erdos307.FactorExtra.G005
import Erdos307.FactorExtra.G006
import Erdos307.FactorExtra.G007
import Erdos307.FactorExtra.G008
import Erdos307.FactorExtra.G009
import Erdos307.FactorExtra.G010
import Erdos307.FactorExtra.G011
import Erdos307.FactorExtra.G012
import Erdos307.FactorExtra.G013
import Erdos307.FactorExtra.G014
import Erdos307.FactorExtra.G015
import Erdos307.FactorExtra.G016
import Erdos307.FactorAudit.Membership
namespace NewFactor.Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def groups : List (List Row) := [g000,g001,g002,g003,g004,g005,g006,g007,g008,g009,g010,g011,g012,g013,g014,g015,g016]
def rows := groups.flatten
private theorem all_ok : groups.all (·.all Row.ok) = true := by
  simp [groups,g000_ok,g001_ok,g002_ok,g003_ok,g004_ok,g005_ok,g006_ok,g007_ok,g008_ok,g009_ok,g010_ok,g011_ok,g012_ok,g013_ok,g014_ok,g015_ok,g016_ok]
theorem row_ok {r : Row} (h : r ∈ rows) : Row.ok r = true := by
  obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp h
  exact List.all_eq_true.mp (List.all_eq_true.mp all_ok g hg) r hr
private theorem all_link : groups.all (·.all Row.link) = true := by
  simp [groups,g000_link,g001_link,g002_link,g003_link,g004_link,g005_link,g006_link,g007_link,g008_link,g009_link,g010_link,g011_link,g012_link,g013_link,g014_link,g015_link,g016_link]
theorem row_link {r : Row} (h : r ∈ rows) : Row.link r = true := by
  obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp h
  exact List.all_eq_true.mp (List.all_eq_true.mp all_link g hg) r hr
private theorem all_pin : groups.all (·.all pinnedAt) = true := by
  simp [groups,g000_pin,g001_pin,g002_pin,g003_pin,g004_pin,g005_pin,g006_pin,g007_pin,g008_pin,g009_pin,g010_pin,g011_pin,g012_pin,g013_pin,g014_pin,g015_pin,g016_pin]
theorem row_pin {r : Row} (h : r ∈ rows) : pinnedAt r = true := by
  obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp h
  exact List.all_eq_true.mp (List.all_eq_true.mp all_pin g hg) r hr
theorem count : rows.length = 247 := by decide
theorem survivors {r : Row} (h : r ∈ rows) : r.pool ∈ Erdos307.survivorPools :=
  pinned_of_check (row_pin h)

theorem distinct_pools : (rows.map Row.pool).Nodup := by
  apply List.Nodup.of_map code
  apply List.Pairwise.nodup (r := (· < ·))
  apply List.isChain_iff_pairwise.mp
  decide

theorem distinct_ids : (rows.map Row.id).Nodup := by
  apply List.Pairwise.nodup (r := (· < ·))
  apply List.isChain_iff_pairwise.mp
  decide

theorem disjoint_ids {r : Row} (h : r ∈ rows) : r.id ∉ NewFactor.rows.map Row.id := by
  have hd : rows.all (fun u => !(NewFactor.rows.map Row.id).contains u.id) = true := by decide
  simpa using List.all_eq_true.mp hd r h

theorem no_square {r : Row} (h : r ∈ rows) (q x : Int) : x^2 ≠ (r.coeff:Int)*q+r.d :=
  no_int_root (row_ok h) q x
end NewFactor.Extra
