import Erdos307.TailAudit.GridDNew.R0142
import Erdos307.TailAudit.GridDNew.R0325
import Erdos307.TailAudit.GridDNew.R0423
import Erdos307.TailAudit.GridDNew.R0510
import Erdos307.TailAudit.GridDNew.R0511
import Erdos307.TailAudit.GridDNew.R0643
import Erdos307.TailAudit.GridDNew.R0658
import Erdos307.TailAudit.GridDNew.R0849
import Erdos307.TailAudit.GridDNew.R0866
import Erdos307.TailAudit.GridDNew.R1148
import Erdos307.TailAudit.GridDNew.R1200
import Erdos307.TailAudit.GridDNew.R1375
import Erdos307.TailAudit.GridDNew.R1397
import Erdos307.TailAudit.GridDNew.R1449
import Erdos307.TailAudit.GridDNew.R1480
import Erdos307.TailAudit.GridDNew.R1723
import Erdos307.TailAudit.GridDNew.R1824
import Erdos307.TailAudit.GridDNew.R1913
import Erdos307.TailAudit.GridDNew.R1959
import Erdos307.TailAudit.GridDNew.R2024
import Erdos307.TailAudit.GridDNew.R2287
import Erdos307.TailAudit.GridDNew.R2471
import Erdos307.TailAudit.GridDNew.R2600
import Erdos307.TailAudit.GridDNew.R2617
import Erdos307.TailAudit.GridDNew.R2623
import Erdos307.TailAudit.GridDNew.R2661
import Erdos307.TailAudit.GridDNew.R2682
import Erdos307.TailAudit.GridDNew.R2701
import Erdos307.TailAudit.GridDNew.R2797
import Erdos307.TailAudit.GridDNew.R3153
import Erdos307.TailAudit.GridDNew.R3232
import Erdos307.TailAudit.GridDNew.R3258
import Erdos307.TailAudit.GridDNew.R3271
import Erdos307.TailAudit.GridDNew.R3336
import Erdos307.TailAudit.GridDNew.R3371
import Erdos307.TailAudit.GridDNew.R3579
import Erdos307.TailAudit.GridDNew.R3627
import Erdos307.TailAudit.GridDNew.R3664
import Erdos307.FactorAudit.CheckedJacobiFamily
import Erdos307.FactorAudit.LiveJacobi.R66
import Erdos307.FactorAudit.LiveJacobi.R179
import Erdos307.FactorAudit.LiveJacobi.R341
import Erdos307.FactorAudit.LiveJacobi.R446
import Erdos307.FactorAudit.LiveJacobi.R650
import Erdos307.FactorAudit.LiveJacobi.R893
import Erdos307.FactorAudit.LiveJacobi.R1062
import Erdos307.FactorAudit.LiveJacobi.R1151
import Erdos307.FactorAudit.LiveJacobi.R1186
import Erdos307.FactorAudit.LiveJacobi.R1278
import Erdos307.FactorAudit.LiveJacobi.R1309
import Erdos307.FactorAudit.LiveJacobi.R1566
import Erdos307.FactorAudit.LiveJacobi.R1867
import Erdos307.FactorAudit.LiveJacobi.R2056
import Erdos307.FactorAudit.LiveJacobi.R2184
import Erdos307.FactorAudit.LiveJacobi.R3010
import Erdos307.FactorAudit.LiveJacobi.R3031
import Erdos307.FactorAudit.LiveJacobi.R3180
import Erdos307.FactorAudit.LiveJacobi.R3219
import Erdos307.FactorAudit.LiveJacobi.R3399
import Erdos307.FactorAudit.LiveJacobi.R3413
import Erdos307.FactorAudit.LiveJacobi.R3680
import Erdos307.TailInversion.Residual3593
import Erdos307.TailAudit.DNewSets.First450
import Erdos307.TailAudit.EarlyJacobiFamilies


namespace NewFactor.Progress3698Batch.R377
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨377,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 271, 311, 313, 419],182559597558318996302305330948965233619321539272770190967366043835284998125271725813390926086851317717815173726770,730241538796054374607523740025759754207993174345974303463787560685018117735111527243304753221520583711612213756609,3148562778389398302416229898819730707017254893539594323385343878125234024623989741048874115312840351518849529,false,26322358315670386581830567106799539948168328387333⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R377


namespace NewFactor.Progress3698Batch.R506
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨506,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 331, 439],179041348141839701008330332160172190269718252580222023854383519715972243618409861040440780971360251888534254907590,716191898730792391368318666254994718398724931589214199544238819877072714076289445866839090823595428029716755526743,26506163433587334997337614305957319851921268326104126704741013183739602650001705075966938154420475579735896383,false,119491949867217105906864265268133681394412428039⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R506


namespace NewFactor.Progress3698Batch.R834
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨834,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 281, 283, 307, 359],148137439556267676043095728629256748143609021321691577268649405702259656889089090261520388127850069347744304995510,592635176586688543927823410218620366857553896857420832134106428066421344777235481805974659445044061722294638259727,85418361617839755440495701593374283117811570654523059508805257382717220879120759893106933643784331317418277687,false,1157261229779095882174680341250508408846712177⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R834


namespace NewFactor.Progress3698Batch.R1235
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨1235,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 271, 307, 311, 349],156275946753014802071806340466600593371821915004033688972437683643987231800918660765320150018978530830966696162690,625162640513257485706278066728733593442326151515676727753340298593929637507588188256034889441525646912657405064553,58853501198277419052704862331219955038491499541971863589564017980710303913545194754289365611523588790620413793,true,9566922764762634759490821402018258221457103452369757⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R1235


namespace NewFactor.Progress3698Batch.R1312
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨1312,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 269, 271, 283, 311, 431],181965298157164983831710534468968619180840050125742662031843129195343414360090611171159589995136011991977308871170,727865357202248482315950321421942727497587155217997298977872086113816986176174961055262891833598145133419529438889,4164573588546989108183546068250774226954715026650850499569332443328735812516370624531853054097165510293954209,false,6881817496670413605197017388023126557645915846643⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R1312


namespace NewFactor.Progress3698Batch.R1966
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨1966,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251, 263, 269, 283, 293, 311, 353],171736909064551156925369795310581772882819152616672519766366279326482948418775703336919548122368725618292884757570,686948393880890762271680402015104086899629848308588731107728963924893661045337558381568653002795666222729059406489,757622686134570201220772776995368353237841898652042263846618961867370234745033890460513320763749557520376209,false,45642197980684886039951111592897444075210838444075553⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R1966


namespace NewFactor.Progress3698Batch.R2153
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨2153,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 241, 251, 257, 263, 271, 277, 307, 379],158745390024892041560366023316782751539839429361930590443446248707439699020902876764946141553116156140897450488370,635036236826734546928126786952477196925578997805653486892728212700339285187975458923852798516381057083019793324849,54676727166380686662693685346190766221280357931125118943217870580489104363951864068232303916432519429991371369,true,2289179379856455391481571409535783593598090209⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R2153


namespace NewFactor.Progress3698Batch.R2200
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨2200,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 241, 251, 257, 263, 277, 283, 307, 367],160525902826191593029833564222262638694557078473741084559744236989975509254398287235627561439096837598942157991730,642147633213648580650644269908992125551188248538787253122803758257662816522958524788327532969690733302357044607921,44021908882208531310013019941570772959934643822914883826810297760779505365375845817287213303382906588412641001,false,499573598337428125864292218002728501221607⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R2200


namespace NewFactor.Progress3698Batch.R2646
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨2646,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 239, 241, 251, 257, 269, 277, 281, 293, 401],174385780799120153136394568567388589765627037214338865540139533867312632710661532542876402884679207712966556346430,697548606132718830424263130529280476893733167227762219657017798386300919242862284053834110883518962507326591749611,5482936238217878684856259726117831225018370406757496459662917050388400216153882328499344802131655460366363891,true,4660364239988074314666547966209047896934709652972393⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R2646


namespace NewFactor.Progress3698Batch.R3028
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨3028,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 269, 271, 281, 283, 311],130033682654565937594447519292301094027739182518756580064316028989926608762313203745864264500622479070772262859730,520248987496320995742737279626091602716118893716097257799641212892655416839565118885292997003237239451243022378001,114256878057245364947202456887226605162163641070937542377096932948981790312303901835939000747323168153970939081,false,122844125784235761699193830818940194651579924047⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R3028


namespace NewFactor.Progress3698Batch.R3273
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨3273,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 239, 241, 251, 263, 269, 271, 277, 281, 283, 307],156163783316321713184835912876979433073427998005363275618803903066868206944179198511647079820443365106869398547710,624678567187312093001433950337640951521638006205084733234456211096377580028810267458162058731549266256216648909947,23433922025240262090298829723219227926014183631630759240598828904752252093473411573739449775805828739054719107,false,8251616205464755361736623232563763195901⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.Progress3698Batch.R3273

namespace Erdos307.TwoDomain.Progress3698
open Finset TailCertificate
open TailCertificate.GPU12Families.First3593
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def selected : List ECFamilies.Group := [GridDNew.family142,GridDNew.family297,GridDNew.family325,GridDNew.family407,GridDNew.family415,GridDNew.family423,GridDNew.family439,GridDNew.family510,GridDNew.family511,GridDNew.family608,GridDNew.family643,GridDNew.family658,GridDNew.family770,GridDNew.family817,GridDNew.family849,GridDNew.family866,GridDNew.family899,GridDNew.family945,GridDNew.family1092,GridDNew.family1104,GridDNew.family1148,GridDNew.family1200,GridDNew.family1375,GridDNew.family1389,GridDNew.family1397,GridDNew.family1449,GridDNew.family1480,GridDNew.family1552,GridDNew.family1723,GridDNew.family1824,GridDNew.family1913,GridDNew.family1914,GridDNew.family1959,GridDNew.family1967,GridDNew.family2020,GridDNew.family2024,GridDNew.family2128,GridDNew.family2287,GridDNew.family2342,GridDNew.family2429,GridDNew.family2471,GridDNew.family2579,GridDNew.family2600,GridDNew.family2617,GridDNew.family2623,GridDNew.family2661,GridDNew.family2682,GridDNew.family2696,GridDNew.family2701,GridDNew.family2724,GridDNew.family2797,GridDNew.family2809,GridDNew.family2810,GridDNew.family2824,GridDNew.family2883,GridDNew.family3029,GridDNew.family3064,GridDNew.family3083,GridDNew.family3153,GridDNew.family3183,GridDNew.family3232,GridDNew.family3258,GridDNew.family3271,GridDNew.family3336,GridDNew.family3371,GridDNew.family3449,GridDNew.family3520,GridDNew.family3579,GridDNew.family3627,GridDNew.family3664]
def closed := NewFactor.GPU13Row2905.r.pool :: NewFactor.GPU13Row3504.r.pool :: NewFactor.LiveJacobi.R66.r.pool :: NewFactor.LiveJacobi.R179.r.pool :: NewFactor.LiveJacobi.R341.r.pool :: NewFactor.LiveJacobi.R446.r.pool :: NewFactor.LiveJacobi.R650.r.pool :: NewFactor.LiveJacobi.R893.r.pool :: NewFactor.LiveJacobi.R1062.r.pool :: NewFactor.LiveJacobi.R1151.r.pool :: NewFactor.LiveJacobi.R1186.r.pool :: NewFactor.LiveJacobi.R1278.r.pool :: NewFactor.LiveJacobi.R1309.r.pool :: NewFactor.LiveJacobi.R1566.r.pool :: NewFactor.LiveJacobi.R1867.r.pool :: NewFactor.LiveJacobi.R2056.r.pool :: NewFactor.LiveJacobi.R2184.r.pool :: NewFactor.LiveJacobi.R3010.r.pool :: NewFactor.LiveJacobi.R3031.r.pool :: NewFactor.LiveJacobi.R3180.r.pool :: NewFactor.LiveJacobi.R3219.r.pool :: NewFactor.LiveJacobi.R3399.r.pool :: NewFactor.LiveJacobi.R3413.r.pool :: NewFactor.LiveJacobi.R3680.r.pool :: NewFactor.Progress3698Batch.R377.r.pool :: NewFactor.Progress3698Batch.R506.r.pool :: NewFactor.Progress3698Batch.R834.r.pool :: NewFactor.Progress3698Batch.R1235.r.pool :: NewFactor.Progress3698Batch.R1312.r.pool :: NewFactor.Progress3698Batch.R1966.r.pool :: NewFactor.Progress3698Batch.R2153.r.pool :: NewFactor.Progress3698Batch.R2200.r.pool :: NewFactor.Progress3698Batch.R2646.r.pool :: NewFactor.Progress3698Batch.R3028.r.pool :: NewFactor.Progress3698Batch.R3273.r.pool :: ECFamilies.pools selected
def rest := Residual3593.tails.filter (fun v => decide (v∉closed))
theorem counts : closed.length=105 ∧ rest.length=0 := by decide +kernel
theorem distinct : rest.Nodup := by
  apply LiveFamilies.unique_of_sorted
  decide +kernel

theorem closed_excludes {v : List Nat} (h : v∈closed) : CertifiedKill.excludesFamily v := by
  intro q qp fresh P Q hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.GPU13Row2905.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.GPU13Row3504.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R66.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R179.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R341.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R446.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R650.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R893.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R1062.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R1151.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R1186.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R1278.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R1309.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R1566.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R1867.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R2056.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R2184.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R3010.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R3031.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R3180.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R3219.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R3399.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R3413.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.LiveJacobi.R3680.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R377.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R506.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R834.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R1235.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R1312.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R1966.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R2153.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R2200.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R2646.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R3028.excludes qp fresh hp hq hu
  rcases List.mem_cons.mp h with rfl|h
  · exact NewFactor.Progress3698Batch.R3273.excludes qp fresh hp hq hu
  exact ECFamilies.no_solution h qp fresh hp hq hu

theorem rest_spec (v : List Nat) : v∈rest ↔ v∈remaining ∧ v∉closed := by
  simp [rest,←Residual3593.exact_complement]

theorem rest_card : rest.toFinset.card=0 := by
  rw [List.toFinset_card_of_nodup distinct,counts.2]

theorem sixtyone_of_rest (finish : ∀ v∈rest, CertifiedKill.excludesFamily v)
    {P Q : Finset ℕ} (hp : ∀ p∈P,p.Prime) (hq : ∀ p∈Q,p.Prime)
    (eqn : (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)=1) : 61≤(P∪Q).card := by
  apply sixtyone_of_single_remaining _ hp hq eqn
  intro v listed
  by_cases h : v∈closed
  · exact closed_excludes h
  · exact finish v ((rest_spec v).2 ⟨listed,h⟩)

theorem solution_in_rest {P Q : Finset ℕ} (hp : ∀ p∈P,p.Prime) (hq : ∀ p∈Q,p.Prime)
    (eqn : (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)=1) (size : (P∪Q).card=60) :
    ∃ q∈P∪Q,(∀ p∈P∪Q,p≤q) ∧ ∃ v∈rest,(P∪Q).erase q=(forced39++v).toFinset := by
  obtain ⟨q,mem,maxi,_,v,hv,shape⟩ := solution_in_remaining hp hq eqn size
  refine ⟨q,mem,maxi,v,(rest_spec v).2 ⟨hv,?_⟩,shape⟩
  intro hit
  have prime := (mem_union.mp mem).elim (hp q) (hq q)
  have fresh : q∉(forced39++v).toFinset := by rw [←shape]; exact Finset.notMem_erase q (P∪Q)
  have union : P∪Q=(forced39++v).toFinset∪{q} := by
    rw [←shape,Finset.union_singleton,insert_erase mem]
  exact closed_excludes hit prime fresh hp hq union eqn

#print axioms counts
#print axioms distinct
#print axioms closed_excludes
#print axioms rest_spec
#print axioms rest_card
#print axioms sixtyone_of_rest
#print axioms solution_in_rest
end Erdos307.TwoDomain.Progress3698

namespace Erdos307
open TwoDomain.Progress3698

theorem erdos307_sixtyone {P Q : Finset ℕ} (hp : ∀ p∈P,p.Prime) (hq : ∀ p∈Q,p.Prime)
    (eqn : (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)=1) : 61≤(P∪Q).card := by
  apply sixtyone_of_rest _ hp hq eqn
  intro v hv
  have empty : rest.toFinset=∅ := Finset.card_eq_zero.mp rest_card
  have present : v∈rest.toFinset := List.mem_toFinset.mpr hv
  simp [empty] at present

#print axioms erdos307_sixtyone
end Erdos307
