import Frame5.Core

namespace Erdos307.Next61.FrameFive
open Finset Scenario283 Frame283 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def negatives : List (ℕ × Bool × ℕ) := [
  (307,true,3169),
  (331,true,2647),
  (347,true,13523513),
  (359,true,307),
  (367,true,416452831),
  (379,true,5780922422991481059008034484613),
  (383,true,509),
  (419,false,40883),
  (431,true,55787),
  (439,false,607),
  (443,true,251971),
  (463,true,3907),
  (467,false,443),
  (479,false,127597),
  (491,false,10020771208709),
  (499,false,839),
  (503,false,12242697274777),
  (523,true,28387),
  (547,true,91323829),
  (563,true,9862035840451),
  (571,true,15638266447553864485621680199183),
  (599,false,57816851),
  (619,false,5669),
  (643,true,311),
  (647,true,353),
  (659,true,1669),
  (683,true,1762297),
  (691,true,184380377527),
  (739,false,1087),
  (743,true,38010593932192289),
  (751,true,281),
  (787,true,45061),
  (811,true,1261424018068801),
  (823,false,57737),
  (827,true,661),
  (839,true,619),
  (863,true,59723),
  (883,true,2963),
  (887,false,924353467),
  (907,true,1949),
  (911,false,35831),
  (919,true,419),
  (947,true,55631),
  (967,true,2917),
  (971,false,51578142487089212224814658055498147),
  (983,true,779821220454001567),
  (991,false,58760399),
  (1019,true,255173),
  (1031,true,907),
  (1039,true,110503),
  (1051,false,1411897),
  (1063,true,383),
  (1091,true,397051),
  (1103,true,349),
  (1123,true,151196431),
  (1151,true,337),
  (1163,true,463),
  (1171,true,3091763),
  (1187,false,482211841688754051257),
  (1231,false,7464577),
  (1259,true,9767291),
  (1279,true,859),
  (1283,false,8559720104333),
  (1291,true,79292409192939097409),
  (1303,true,1615952759),
  (1319,false,705689047568797),
  (1327,true,587),
  (1367,true,3854309597806711631333),
  (1399,true,853),
  (1423,false,1871),
  (1427,true,60305075078107),
  (1439,true,563),
  (1447,false,170189),
  (1459,true,830639536427),
  (1483,false,153689),
  (1499,false,40488001)]

private theorem checked : negatives.all conflict = true := by decide +kernel

theorem negative_rows {u : ℕ} (h : u ∈ negatives.map Prod.fst) : excluded u := by
  obtain ⟨⟨w,side,l⟩,hr,he⟩ := List.mem_map.mp h
  change w=u at he
  subst u
  exact conflict_sound (List.all_eq_true.mp checked _ hr)

end Erdos307.Next61.FrameFive

