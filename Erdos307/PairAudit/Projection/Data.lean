import Erdos307.PairAudit.Projection.Words000
import Erdos307.PairAudit.Projection.Words001
import Erdos307.PairAudit.Projection.Words002
import Erdos307.PairAudit.Projection.Words003
import Erdos307.PairAudit.Projection.Words004
import Erdos307.PairAudit.Projection.Words005
import Erdos307.PairAudit.Projection.Words006
import Erdos307.PairAudit.Projection.Words007
import Erdos307.PairAudit.Projection.Words008
import Erdos307.PairAudit.Projection.Words009
import Erdos307.PairAudit.Projection.Words010
import Erdos307.PairAudit.Projection.Words011
import Erdos307.PairAudit.Projection.Words012
import Erdos307.PairAudit.Projection.Words013
import Erdos307.PairAudit.Projection.Words014
import Erdos307.PairAudit.Projection.Words015
import Erdos307.PairAudit.Projection.Words016
import Erdos307.PairAudit.Projection.Words017
import Erdos307.PairAudit.Projection.Words018
import Erdos307.PairAudit.Projection.Words019
import Erdos307.PairAudit.Projection.Words020
import Erdos307.PairAudit.Projection.Words021
import Erdos307.PairAudit.Projection.Words022
import Erdos307.PairAudit.Projection.Words023
import Erdos307.PairAudit.Projection.Words024
import Erdos307.PairAudit.Projection.Words025
import Erdos307.PairAudit.Projection.Words026
import Erdos307.PairAudit.Projection.Words027
import Erdos307.PairAudit.Projection.Words028
import Erdos307.PairAudit.Projection.Words029
import Erdos307.PairAudit.Projection.Words030
import Erdos307.PairAudit.Projection.Words031
import Erdos307.PairAudit.Projection.Words032
import Erdos307.PairAudit.Projection.Words033
import Erdos307.PairAudit.Projection.Words034
import Erdos307.PairAudit.Projection.Words035
import Erdos307.PairAudit.Projection.Words036
import Erdos307.PairAudit.Projection.Words037
import Erdos307.PairAudit.Projection.Words038
import Erdos307.PairAudit.Projection.Words039
import Erdos307.PairAudit.Projection.Words040
import Erdos307.PairAudit.Projection.Words041
import Erdos307.PairAudit.Projection.Words042
import Erdos307.PairAudit.Projection.Words043
import Erdos307.PairAudit.Projection.Words044
import Erdos307.PairAudit.Projection.Words045
import Erdos307.PairAudit.Projection.Words046
import Erdos307.PairAudit.Projection.Words047
import Erdos307.PairAudit.ProjectionCore
import Erdos307.PairAudit.Low.Data

namespace PairBits.Projection
open PairBits.Low
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 65536
def smallPrimes : Packed := ⟨245,11,32,storage0000⟩
def tags : Packed := ⟨245,26,32,storage0001⟩
def reversePrime : Packed := ⟨2001,9,32,(.fork storage0002 storage0003)⟩
def reversePair : Packed := ⟨60025,15,32,(.fork (.fork (.fork (.fork (.fork (.fork storage0004 storage0005) (.fork storage0006 storage0007)) (.fork (.fork storage0008 storage0009) (.fork storage0010 storage0011))) (.fork (.fork (.fork storage0012 storage0013) (.fork storage0014 storage0015)) (.fork (.fork storage0016 storage0017) (.fork storage0018 storage0019)))) (.fork (.fork (.fork (.fork storage0020 storage0021) (.fork storage0022 storage0023)) (.fork (.fork storage0024 storage0025) (.fork storage0026 storage0027))) (.fork (.fork (.fork storage0028 storage0029) (.fork storage0030 storage0031)) (.fork (.fork storage0032 storage0033) (.fork storage0034 storage0035))))) (.fork (.fork (.fork (.fork (.fork storage0036 storage0037) (.fork storage0038 storage0039)) (.fork (.fork storage0040 storage0041) (.fork storage0042 storage0043))) (.fork (.fork (.fork storage0044 storage0045) (.fork storage0046 storage0047)) (.fork (.fork storage0048 storage0049) (.fork storage0050 storage0051)))) (.fork (.fork (.fork (.fork storage0052 storage0053) (.fork storage0054 storage0055)) (.fork (.fork storage0056 storage0057) (.fork storage0058 storage0059))) (.fork (.fork (.fork storage0060 storage0061) (.fork storage0062 storage0063)) (.fork (.fork storage0064 storage0065) (.fork storage0066 storage0067))))))⟩
def signatures : Packed := ⟨28512,26,32,(.fork (.fork (.fork (.fork (.fork storage0068 storage0069) (.fork storage0070 storage0071)) (.fork (.fork storage0072 storage0073) (.fork storage0074 storage0075))) (.fork (.fork (.fork storage0076 storage0077) (.fork storage0078 storage0079)) (.fork (.fork storage0080 storage0081) (.fork storage0082 storage0083)))) (.fork (.fork (.fork (.fork storage0084 storage0085) (.fork storage0086 storage0087)) (.fork (.fork storage0088 storage0089) (.fork storage0090 storage0091))) (.fork (.fork (.fork storage0092 storage0093) (.fork storage0094 storage0095)) (.fork (.fork storage0096 storage0097) (.fork storage0098 storage0099)))))⟩
def tails : Packed := ⟨28512,22,32,(.fork (.fork (.fork (.fork (.fork storage0100 storage0101) (.fork storage0102 storage0103)) (.fork (.fork storage0104 storage0105) (.fork storage0106 storage0107))) (.fork (.fork (.fork storage0108 storage0109) (.fork storage0110 storage0111)) (.fork (.fork storage0112 storage0113) (.fork storage0114 storage0115)))) (.fork (.fork (.fork (.fork storage0116 storage0117) (.fork storage0118 storage0119)) (.fork (.fork storage0120 storage0121) (.fork storage0122 storage0123))) (.fork (.fork (.fork storage0124 storage0125) (.fork storage0126 storage0127)) (.fork (.fork storage0128 storage0129) (.fork storage0130 storage0131)))))⟩
def offsets : Packed := ⟨16385,15,32,(.fork (.fork (.fork (.fork storage0132 storage0133) (.fork storage0134 storage0135)) (.fork (.fork storage0136 storage0137) (.fork storage0138 storage0139))) (.fork (.fork (.fork storage0140 storage0141) (.fork storage0142 storage0143)) (.fork (.fork storage0144 storage0145) (.fork storage0146 storage0147))))⟩

def table : Tables := ⟨smallPrimes,tags,reversePrime,reversePair,signatures,tails,offsets⟩
theorem prime_count : table.primes.length=245 := rfl
theorem signature_count : table.signatures.length=28512 := rfl
end PairBits.Projection
