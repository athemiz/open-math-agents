import AncorasDoQuintoLimiteInferior
import QuintoLimiteInferiorParte001
import QuintoLimiteInferiorParte002
import QuintoLimiteInferiorParte003
import QuintoLimiteInferiorParte004
import QuintoLimiteInferiorParte005
import QuintoLimiteInferiorParte006
import QuintoLimiteInferiorParte007
import QuintoLimiteInferiorParte008
import QuintoLimiteInferiorParte009
import QuintoLimiteInferiorParte010
import QuintoLimiteInferiorParte011
import QuintoLimiteInferiorParte012
import QuintoLimiteInferiorParte013
import QuintoLimiteInferiorParte014
import QuintoLimiteInferiorParte015
import QuintoLimiteInferiorParte016
import QuintoLimiteInferiorParte017
import QuintoLimiteInferiorParte018
import QuintoLimiteInferiorParte019
import QuintoLimiteInferiorParte020
import QuintoLimiteInferiorParte021
import QuintoLimiteInferiorParte022
import QuintoLimiteInferiorParte023
import QuintoLimiteInferiorParte024
import QuintoLimiteInferiorParte025
import QuintoLimiteInferiorParte026
import QuintoLimiteInferiorParte027
import QuintoLimiteInferiorParte028
import QuintoLimiteInferiorParte029
import QuintoLimiteInferiorParte030
import QuintoLimiteInferiorParte031
import QuintoLimiteInferiorParte032
import QuintoLimiteInferiorParte033
import QuintoLimiteInferiorParte034
import QuintoLimiteInferiorParte035
import QuintoLimiteInferiorParte036
import QuintoLimiteInferiorParte037
import QuintoLimiteInferiorParte038
import QuintoLimiteInferiorParte039
import QuintoLimiteInferiorParte040
import QuintoLimiteInferiorParte041
import QuintoLimiteInferiorParte042
import QuintoLimiteInferiorParte043
import QuintoLimiteInferiorParte044
import QuintoLimiteInferiorParte045
import QuintoLimiteInferiorParte046
import QuintoLimiteInferiorParte047
import QuintoLimiteInferiorParte048
import QuintoLimiteInferiorParte049
import QuintoLimiteInferiorParte050
import QuintoLimiteInferiorParte051
import QuintoLimiteInferiorParte052
import QuintoLimiteInferiorParte053
import QuintoLimiteInferiorParte054
import QuintoLimiteInferiorParte055

namespace OMA.S_mo_212985.LowerFactors.Range.Fifth

open Progress

theorem checked_before_fifth : State 305000000 419791180 4555414934306181 := by
  have h := start_at_305m
  have h := part001 h
  have h := part002 h
  have h := part003 h
  have h := part004 h
  have h := part005 h
  have h := part006 h
  have h := part007 h
  have h := part008 h
  have h := part009 h
  have h := part010 h
  have h := part011 h
  have h := part012 h
  have h := part013 h
  have h := part014 h
  have h := part015 h
  have h := part016 h
  have h := part017 h
  have h := part018 h
  have h := part019 h
  have h := part020 h
  have h := part021 h
  have h := part022 h
  have h := part023 h
  have h := part024 h
  have h := part025 h
  have h := part026 h
  have h := part027 h
  have h := part028 h
  have h := part029 h
  have h := part030 h
  have h := part031 h
  have h := part032 h
  have h := part033 h
  have h := part034 h
  have h := part035 h
  have h := part036 h
  have h := part037 h
  have h := part038 h
  have h := part039 h
  have h := part040 h
  have h := part041 h
  have h := part042 h
  have h := part043 h
  have h := part044 h
  have h := part045 h
  have h := part046 h
  have h := part047 h
  have h := part048 h
  have h := part049 h
  have h := part050 h
  have h := part051 h
  have h := part052 h
  have h := part053 h
  have h := part054 h
  have h := part055 h
  exact h

theorem clear_before_fifth {b t : ℕ} (lo : 305000000 ≤ b) (hi : b ≤ 419791180)
    (np : ¬b.Prime) : others (b : ℤ) ≠ total (t : ℤ) :=
  clear_before_fifth_of_state checked_before_fifth lo hi np

theorem fifth_lower_eq : others (419791181 : ℤ) = total (408795555 : ℤ) :=
  fifth_lower_eq_of_state checked_before_fifth

#print axioms checked_before_fifth
#print axioms clear_before_fifth
#print axioms fifth_lower_eq

end OMA.S_mo_212985.LowerFactors.Range.Fifth
