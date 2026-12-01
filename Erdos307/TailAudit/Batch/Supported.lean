import Erdos307.TailAudit.Batch.S000
import Erdos307.TailAudit.Batch.S001
import Erdos307.TailAudit.Batch.S002
import Erdos307.TailAudit.Batch.S003
import Erdos307.TailAudit.Batch.S004
import Erdos307.TailAudit.Batch.S005
import Erdos307.TailAudit.Batch.S006
import Erdos307.TailAudit.Batch.S007
import Erdos307.TailAudit.Batch.S008
import Erdos307.TailAudit.Batch.S009
import Erdos307.TailAudit.Batch.S010
import Erdos307.TailAudit.Batch.S011
import Erdos307.TailAudit.Batch.S012
import Erdos307.TailAudit.Batch.S013
import Erdos307.TailAudit.Batch.S014
import Erdos307.TailAudit.Batch.S015
import Erdos307.TailAudit.Batch.S016
import Erdos307.TailAudit.Batch.S017
import Erdos307.TailAudit.Batch.S018
import Erdos307.TailAudit.Batch.S019
import Erdos307.TailAudit.Batch.S020
import Erdos307.TailAudit.Batch.S021
import Erdos307.TailAudit.Batch.S022

namespace TailCertificate
set_option maxRecDepth 65536
def supportedPrimes : List Nat := Batch.S000 ++ (Batch.S001 ++ (Batch.S002 ++ (Batch.S003 ++ (Batch.S004 ++ (Batch.S005 ++ (Batch.S006 ++ (Batch.S007 ++ (Batch.S008 ++ (Batch.S009 ++ (Batch.S010 ++ (Batch.S011 ++ (Batch.S012 ++ (Batch.S013 ++ (Batch.S014 ++ (Batch.S015 ++ (Batch.S016 ++ (Batch.S017 ++ (Batch.S018 ++ (Batch.S019 ++ (Batch.S020 ++ (Batch.S021 ++ (Batch.S022 ++ ([])))))))))))))))))))))))
theorem supported_ok : Batch.PrimeList supportedPrimes := Batch.primeAppend Batch.S000_ok (Batch.primeAppend Batch.S001_ok (Batch.primeAppend Batch.S002_ok (Batch.primeAppend Batch.S003_ok (Batch.primeAppend Batch.S004_ok (Batch.primeAppend Batch.S005_ok (Batch.primeAppend Batch.S006_ok (Batch.primeAppend Batch.S007_ok (Batch.primeAppend Batch.S008_ok (Batch.primeAppend Batch.S009_ok (Batch.primeAppend Batch.S010_ok (Batch.primeAppend Batch.S011_ok (Batch.primeAppend Batch.S012_ok (Batch.primeAppend Batch.S013_ok (Batch.primeAppend Batch.S014_ok (Batch.primeAppend Batch.S015_ok (Batch.primeAppend Batch.S016_ok (Batch.primeAppend Batch.S017_ok (Batch.primeAppend Batch.S018_ok (Batch.primeAppend Batch.S019_ok (Batch.primeAppend Batch.S020_ok (Batch.primeAppend Batch.S021_ok (Batch.primeAppend Batch.S022_ok (Batch.primeNil)))))))))))))))))))))))
theorem prime_of_mem {p : Nat} (hp : p ∈ supportedPrimes) : p.Prime := supported_ok _ hp
end TailCertificate
