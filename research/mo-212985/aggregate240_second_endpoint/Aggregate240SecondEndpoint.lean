import Aggregate234FirstEndpoint
import Aggregate240SecondPart001
import Aggregate240SecondPart002
import Aggregate240SecondPart003
import Aggregate240SecondPart004
import Aggregate240SecondPart005
import Aggregate240SecondPart006

open OMA.S_mo_212985.Progress

namespace OMA.S_mo_212985.BitSieve.Certified

theorem aggregate_second_endpoint : primes (245648639 : ℤ) = 1604393495162324 := by
  have p1 := Aggregate240SecondPart001.endpoint aggregate_first_endpoint
  have p2 := Aggregate240SecondPart002.endpoint p1
  have p3 := Aggregate240SecondPart003.endpoint p2
  have p4 := Aggregate240SecondPart004.endpoint p3
  have p5 := Aggregate240SecondPart005.endpoint p4
  have p6 := Aggregate240SecondPart006.endpoint p5
  exact p6

#print axioms aggregate_second_endpoint

end OMA.S_mo_212985.BitSieve.Certified
