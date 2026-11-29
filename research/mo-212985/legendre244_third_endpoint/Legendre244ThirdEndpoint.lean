import Aggregate240SecondEndpoint
import Legendre244ThirdPart001
import Legendre244ThirdPart002
import Legendre244ThirdPart003
import Legendre244ThirdPart004
import Legendre244ThirdPart005
import Legendre244ThirdPart006
import Legendre244ThirdPart007

open OMA.S_mo_212985.Progress

namespace OMA.S_mo_212985.BitSieve.Certified

theorem aggregate_third_endpoint : primes (372208231 : ℤ) = 3603539176047851 := by
  have p1 := Legendre244ThirdPart001.endpoint aggregate_second_endpoint
  have p2 := Legendre244ThirdPart002.endpoint p1
  have p3 := Legendre244ThirdPart003.endpoint p2
  have p4 := Legendre244ThirdPart004.endpoint p3
  have p5 := Legendre244ThirdPart005.endpoint p4
  have p6 := Legendre244ThirdPart006.endpoint p5
  have p7 := Legendre244ThirdPart007.endpoint p6
  exact p7

#print axioms aggregate_third_endpoint

end OMA.S_mo_212985.BitSieve.Certified
