import Erdos307.FactorAudit.G000
import Erdos307.FactorAudit.G001
import Erdos307.FactorAudit.G002
import Erdos307.FactorAudit.G003
import Erdos307.FactorAudit.G004
import Erdos307.FactorAudit.G005
import Erdos307.FactorAudit.G006
import Erdos307.FactorAudit.G007
import Erdos307.FactorAudit.G008
import Erdos307.FactorAudit.G009
import Erdos307.FactorAudit.G010
import Erdos307.FactorAudit.G011
import Erdos307.FactorAudit.G012
import Erdos307.FactorAudit.G013
import Erdos307.FactorAudit.G014
import Erdos307.FactorAudit.G015
import Erdos307.FactorAudit.G016
import Erdos307.FactorAudit.G017
import Erdos307.FactorAudit.G018
import Erdos307.FactorAudit.G019
import Erdos307.FactorAudit.G020
import Erdos307.FactorAudit.G021
import Erdos307.FactorAudit.G022
import Erdos307.FactorAudit.G023
import Erdos307.FactorAudit.G024
import Erdos307.FactorAudit.G025
import Erdos307.FactorAudit.G026
import Erdos307.FactorAudit.G027
import Erdos307.FactorAudit.G028
import Erdos307.FactorAudit.G029
import Erdos307.FactorAudit.G030
import Erdos307.FactorAudit.G031
import Erdos307.FactorAudit.G032
import Erdos307.FactorAudit.G033
import Erdos307.FactorAudit.G034
import Erdos307.FactorAudit.G035
import Erdos307.FactorAudit.G036
import Erdos307.FactorAudit.G037
import Erdos307.FactorAudit.G038
import Erdos307.FactorAudit.G039
import Erdos307.FactorAudit.G040
import Erdos307.FactorAudit.G041
import Erdos307.FactorAudit.G042
import Erdos307.FactorAudit.G043
import Erdos307.FactorAudit.G044
import Erdos307.FactorAudit.G045
import Erdos307.FactorAudit.G046
namespace NewFactor
def groups : List (List Row) := [g000,g001,g002,g003,g004,g005,g006,g007,g008,g009,g010,g011,g012,g013,g014,g015,g016,g017,g018,g019,g020,g021,g022,g023,g024,g025,g026,g027,g028,g029,g030,g031,g032,g033,g034,g035,g036,g037,g038,g039,g040,g041,g042,g043,g044,g045,g046]
def rows : List Row := groups.flatten
theorem groups_ok : groups.all (·.all Row.ok) = true := by
  simp [groups,g000_ok,g001_ok,g002_ok,g003_ok,g004_ok,g005_ok,g006_ok,g007_ok,g008_ok,g009_ok,g010_ok,g011_ok,g012_ok,g013_ok,g014_ok,g015_ok,g016_ok,g017_ok,g018_ok,g019_ok,g020_ok,g021_ok,g022_ok,g023_ok,g024_ok,g025_ok,g026_ok,g027_ok,g028_ok,g029_ok,g030_ok,g031_ok,g032_ok,g033_ok,g034_ok,g035_ok,g036_ok,g037_ok,g038_ok,g039_ok,g040_ok,g041_ok,g042_ok,g043_ok,g044_ok,g045_ok,g046_ok]
theorem row_ok {r : Row} (h : r ∈ rows) : r.ok = true := by
  obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp h
  exact List.all_eq_true.mp (List.all_eq_true.mp groups_ok g hg) r hr
theorem groups_link : groups.all (·.all Row.link) = true := by
  simp [groups,g000_link,g001_link,g002_link,g003_link,g004_link,g005_link,g006_link,g007_link,g008_link,g009_link,g010_link,g011_link,g012_link,g013_link,g014_link,g015_link,g016_link,g017_link,g018_link,g019_link,g020_link,g021_link,g022_link,g023_link,g024_link,g025_link,g026_link,g027_link,g028_link,g029_link,g030_link,g031_link,g032_link,g033_link,g034_link,g035_link,g036_link,g037_link,g038_link,g039_link,g040_link,g041_link,g042_link,g043_link,g044_link,g045_link,g046_link]
theorem row_link {r : Row} (h : r ∈ rows) : r.link = true := by
  obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp h
  exact List.all_eq_true.mp (List.all_eq_true.mp groups_link g hg) r hr
set_option maxRecDepth 32768 in
theorem count : rows.length = 750 := by decide
theorem no_square {r : Row} (h : r ∈ rows) (q x : Int) :
    x^2 ≠ (r.coeff:Int)*q+r.d := no_int_root (row_ok h) q x
end NewFactor
