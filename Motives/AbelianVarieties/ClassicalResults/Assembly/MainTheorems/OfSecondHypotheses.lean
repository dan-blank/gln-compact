import Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.FamilyStatements
import Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Main
import Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Main
import Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Main
import Results.Clauses.AbelianVarieties.Assembly.MainFromFaltings

namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian

theorem Known₂'.known₁ (K : Known₂') : Known₁ := known₁_of versalFamilyProperties_holds siegelBaseProperties_holds SiegelFamily.siegelFamily_member_holds (Cv.curvesHead 2) HalfTwist₂.halfTwist K

theorem Known₂.known₁ (K : Known₂) : Known₁ := (K.one VersalFamily.nonempty_witness).known₁

theorem abelianVarieties₂ (K : Known₂) : TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion :=
  abelianVarieties₁ K.known₁

end AbelianMotives.ClassicalResults₂
