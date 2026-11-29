import PellCandidates

namespace OMA.S_mo_212985.PellCandidates

-- The scalar trace recurrence and the two numerical prefix audits use these same positive values.
def recordedValues : Family → List ℤ
  | .square => [1, 36, 1225, 41616, 1413721, 48024900, 1631432881, 55420693056, 1882672131025, 63955431761796, 2172602007770041, 73804512832419600, 2507180834294496361, 85170343853180456676, 2893284510173841030625, 98286503002057414584576, 3338847817559778254844961, 113422539294030403250144100, 3853027488179473932250054441, 130889512058808083293251706896]
  | .three => [3, 300, 29403, 2881200, 282328203, 27665282700, 2710915376403, 265642041604800, 26030209161894003, 2550694855824007500, 249942065661590841003, 24491771739980078410800, 2399943688452386093417403, 235169989696593857076494700, 23044259046577745607403063203]
  | .five => [45, 64980, 93701205, 135117072720, 194838725161125, 280957306565269620, 405140241228393631005, 584211946894037050639680, 842433222280960198628787645]
  | .six => [6, 1176, 228150, 44259936, 8586199446, 1665678432600, 323133029724966, 62686142088210816, 12160788432083173350, 2359130269682047419096, 457659111529885116131286, 88783508506528030482050400, 17223542991154908028401646326]
  | .seven => [28, 25200, 22629628, 20321380800, 18248577328828, 16387202119906800, 14715689255098977628, 13214672563876762003200, 11866761246672077179896028, 10656338384838961430784630000]

def firstOmitted : Family → ℤ
  | .square => 4446390382511295358038307980025
  | .three => 2258102216574922475668423699200
  | .five => 1214788122317197712385661144500
  | .six => 3341278556775545629479437336856
  | .seven => 9569380002824140692767417844028

private def powerValue (f : Family) (n : ℕ) : ℤ := part f * (orbit f n).2 ^ 2

theorem table_matches (f : Family) : (List.range (count f)).map
    (fun k => powerValue f (k+1)) = recordedValues f := by cases f <;> decide

theorem first_omitted_eq (f : Family) : firstOmitted f = powerValue f (count f+1) := by
  cases f <;> decide

theorem exhaustive_table (f : Family) (t y : ℤ) (ht : 0 < t) (hy : 0 < y)
    (htri : t*(t+1) = 2 * part f * y^2)
    (hbound : part f * y^2 < firstOmitted f) : part f * y^2 ∈ recordedValues f := by
  have hb : part f * y^2 < part f * (orbit f (count f+1)).2 ^ 2 := by
    simpa only [first_omitted_eq, powerValue] using hbound
  obtain ⟨n, hn, hlast, hxy⟩ := covers_before f (count f) t y ht hy htri hb
  cases n with
  | zero => omega
  | succ n =>
    rw [← table_matches]
    refine List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), ?_⟩
    simp only [powerValue, hxy]

theorem all_five_through_ten_to_thirty (f : Family) (t y : ℤ) (ht : 0 < t) (hy : 0 < y)
    (htri : t*(t+1) = 2 * part f * y^2) (hbound : part f * y^2 ≤ bound) :
    part f * y^2 ∈ recordedValues f := by
  apply exhaustive_table f t y ht hy htri
  have h : bound < firstOmitted f := by cases f <;> decide
  omega

#print axioms exhaustive_table
#print axioms all_five_through_ten_to_thirty
#print axioms twice_square_impossible

end OMA.S_mo_212985.PellCandidates

