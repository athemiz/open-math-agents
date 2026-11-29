import ExtensaoDaUnicidadeOficial
import PrefixosAteDois26Parte1
import PrefixosAteDois26Parte2
import PrefixosAteDois26Parte3
import PrefixosAteDois26Parte4

namespace OMA.S_mo_212985.BitSieve.Certified.SixtySevenMillion

theorem checked_endpoint : Checked allowed 67108864 128615914639624 := by
  have old : Checked allowedByResidues 60030976 103572246995362 := by
    simpa only [check_by_residues] using HundredTrillion.checked_endpoint
  have verified := part4 (part3 (part2 (part1 old)))
  simpa only [check_by_residues] using verified

/-- The official three-set intersection through the enlarged inclusive bound. -/
theorem certified_interval :
    (integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (128615914639624 : ℤ) = {28} :=
  interval_of_extension checked_endpoint (by decide)

#print axioms checked_endpoint
#print axioms certified_interval

end OMA.S_mo_212985.BitSieve.Certified.SixtySevenMillion
