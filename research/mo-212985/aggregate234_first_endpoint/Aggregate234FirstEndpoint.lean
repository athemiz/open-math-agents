import CertificadoAteDois26
import Aggregate234FirstPart001
import Aggregate234FirstPart002
import Aggregate234FirstPart003
import Aggregate234FirstPart004
import Aggregate234FirstPart005
import Aggregate234FirstPart006
import Aggregate234FirstPart007
import Aggregate234FirstPart008

open OMA.S_mo_212985.Progress

namespace OMA.S_mo_212985.BitSieve.Certified

theorem aggregate_first_endpoint : primes (173297087 : ℤ) = 813577727542343 := by
  have base : primes (67108864 : ℤ) = 128615914639624 := SixtySevenMillion.checked_endpoint.1.symm
  have p1 := Aggregate234FirstPart001.endpoint base
  have p2 := Aggregate234FirstPart002.endpoint p1
  have p3 := Aggregate234FirstPart003.endpoint p2
  have p4 := Aggregate234FirstPart004.endpoint p3
  have p5 := Aggregate234FirstPart005.endpoint p4
  have p6 := Aggregate234FirstPart006.endpoint p5
  have p7 := Aggregate234FirstPart007.endpoint p6
  have p8 := Aggregate234FirstPart008.endpoint p7
  exact p8

#print axioms aggregate_first_endpoint

end OMA.S_mo_212985.BitSieve.Certified
