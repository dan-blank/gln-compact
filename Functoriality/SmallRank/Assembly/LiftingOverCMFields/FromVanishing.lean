import Functoriality.SmallRank.Assembly.LiftingOverCMFields.FromDegreeShifting
import Functoriality.SmallRank.Assembly.LiftingOverCMFields.DegreeShiftingSplit

namespace DerivedPatching
theorem lifting_of_vanishing (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.ModularityLiftingOnePlaceBound := lifting_of_degree_shifting (LocalGlobalTorsion.degreeShiftingUniform_of_unramified (MiddleDegreeVanishing.VH.degreeShifting_unramified_of_vanishing hV))
theorem localGlobal_at_p_of_vanishing (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.LGp := localGlobal_at_p_of_degreeShifting (LocalGlobalTorsion.degreeShiftingUniform_of_unramified (MiddleDegreeVanishing.VH.degreeShifting_unramified_of_vanishing hV))
theorem lift08 (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.Lift := lifting_of_untempered_and_degree_shifting ho (LocalGlobalTorsion.degreeShiftingUniform_of_unramified (MiddleDegreeVanishing.VH.degreeShifting_unramified_of_vanishing hV))
theorem crystalline_galois_rep_of_vanishing (hV : MiddleDegreeVanishing.Van) (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : Q.WeightZeroCrystallineGaloisRep := crystalline_galois_rep_of_degree_shifting (LocalGlobalTorsion.degreeShiftingUniform_of_unramified (MiddleDegreeVanishing.VH.degreeShifting_unramified_of_vanishing hV)) hr
end DerivedPatching
