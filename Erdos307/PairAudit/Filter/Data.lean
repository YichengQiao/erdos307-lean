import Erdos307.PairAudit.Filter.W00
import Erdos307.PairAudit.Filter.W01
import Erdos307.PairAudit.Filter.W02
import Erdos307.PairAudit.Filter.W03
import Erdos307.PairAudit.Filter.W04
import Erdos307.PairAudit.Filter.W05
import Erdos307.PairAudit.Filter.W06
import Erdos307.PairAudit.Filter.W07
import Erdos307.PairAudit.Filter.W08
import Erdos307.PairAudit.Filter.W09
import Erdos307.PairAudit.Filter.W10
import Erdos307.PairAudit.Filter.W11
import Erdos307.PairAudit.Filter.W12
import Erdos307.PairAudit.Filter.W13
import Erdos307.PairAudit.Filter.W14
import Erdos307.PairAudit.Filter.W15
import Erdos307.PairAudit.Filter.W16
import Erdos307.PairAudit.Filter.W17
import Erdos307.PairAudit.Filter.W18
import Erdos307.PairAudit.Filter.W19
import Erdos307.PairAudit.Filter.W20
import Erdos307.PairAudit.Filter.W21
import Erdos307.PairAudit.Filter.W22
import Erdos307.PairAudit.Filter.W23
import Erdos307.PairAudit.Filter.W24
import Erdos307.PairAudit.Filter.W25
import Erdos307.PairAudit.Filter.W26
import Erdos307.PairAudit.Filter.W27
import Erdos307.PairAudit.Filter.W28
import Erdos307.PairAudit.Filter.W29
import Erdos307.PairAudit.Filter.W30
import Erdos307.PairAudit.Filter.W31
import Erdos307.PairAudit.Projection.Data

namespace PairBits.Filter
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def words : WordTree := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip w000) (.tip w064)) (.fork (.tip w032) (.tip w096))) (.fork (.fork (.tip w016) (.tip w080)) (.fork (.tip w048) (.tip w112)))) (.fork (.fork (.fork (.tip w008) (.tip w072)) (.fork (.tip w040) (.tip w104))) (.fork (.fork (.tip w024) (.tip w088)) (.fork (.tip w056) (.tip w120))))) (.fork (.fork (.fork (.fork (.tip w004) (.tip w068)) (.fork (.tip w036) (.tip w100))) (.fork (.fork (.tip w020) (.tip w084)) (.fork (.tip w052) (.tip w116)))) (.fork (.fork (.fork (.tip w012) (.tip w076)) (.fork (.tip w044) (.tip w108))) (.fork (.fork (.tip w028) (.tip w092)) (.fork (.tip w060) (.tip w124)))))) (.fork (.fork (.fork (.fork (.fork (.tip w002) (.tip w066)) (.fork (.tip w034) (.tip w098))) (.fork (.fork (.tip w018) (.tip w082)) (.fork (.tip w050) (.tip w114)))) (.fork (.fork (.fork (.tip w010) (.tip w074)) (.fork (.tip w042) (.tip w106))) (.fork (.fork (.tip w026) (.tip w090)) (.fork (.tip w058) (.tip w122))))) (.fork (.fork (.fork (.fork (.tip w006) (.tip w070)) (.fork (.tip w038) (.tip w102))) (.fork (.fork (.tip w022) (.tip w086)) (.fork (.tip w054) (.tip w118)))) (.fork (.fork (.fork (.tip w014) (.tip w078)) (.fork (.tip w046) (.tip w110))) (.fork (.fork (.tip w030) (.tip w094)) (.fork (.tip w062) (.tip w126))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip w001) (.tip w065)) (.fork (.tip w033) (.tip w097))) (.fork (.fork (.tip w017) (.tip w081)) (.fork (.tip w049) (.tip w113)))) (.fork (.fork (.fork (.tip w009) (.tip w073)) (.fork (.tip w041) (.tip w105))) (.fork (.fork (.tip w025) (.tip w089)) (.fork (.tip w057) (.tip w121))))) (.fork (.fork (.fork (.fork (.tip w005) (.tip w069)) (.fork (.tip w037) (.tip w101))) (.fork (.fork (.tip w021) (.tip w085)) (.fork (.tip w053) (.tip w117)))) (.fork (.fork (.fork (.tip w013) (.tip w077)) (.fork (.tip w045) (.tip w109))) (.fork (.fork (.tip w029) (.tip w093)) (.fork (.tip w061) (.tip w125)))))) (.fork (.fork (.fork (.fork (.fork (.tip w003) (.tip w067)) (.fork (.tip w035) (.tip w099))) (.fork (.fork (.tip w019) (.tip w083)) (.fork (.tip w051) (.tip w115)))) (.fork (.fork (.fork (.tip w011) (.tip w075)) (.fork (.tip w043) (.tip w107))) (.fork (.fork (.tip w027) (.tip w091)) (.fork (.tip w059) (.tip w123))))) (.fork (.fork (.fork (.fork (.tip w007) (.tip w071)) (.fork (.tip w039) (.tip w103))) (.fork (.fork (.tip w023) (.tip w087)) (.fork (.tip w055) (.tip w119)))) (.fork (.fork (.fork (.tip w015) (.tip w079)) (.fork (.tip w047) (.tip w111))) (.fork (.fork (.tip w031) (.tip w095)) (.fork (.tip w063) (.tip w127))))))))
def possible (s : Nat) : Bool := (words.read ((s/8192)%128)).testBit (s%8192)
def slice (lo count : Nat) : Bool := (List.range count).all
  (fun j => possible (Projection.table.signatures.atIndex (lo+j)))

end PairBits.Filter
