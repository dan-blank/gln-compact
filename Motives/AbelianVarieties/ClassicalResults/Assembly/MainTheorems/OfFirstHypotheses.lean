import Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.FirstHypothesesShort
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.OfFaltings
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.EndomorphismKernel
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.WeilRestriction.Main
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.Main
import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Main
import Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.BaseChange
import Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.Main

namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian

theorem classicalTheorems_of_faltings (hF : MainClauses.AbelianCuspForms.Faltings) : NumberFieldAbelianVarietyTheorems := abelian_inputs_of_faltings hF kernel rosati weilRestriction

theorem Known₁.moduli_full (K : Known₁) : ∃ M : Moduli 2, M.Pairing ∧ M.HasCurves := Curves.moduli K.moduli

theorem Known₁.known' (K : Known₁) : Hodge.Known' := ⟨classicalTheorems_of_faltings K.faltings, K.untwist, K.moduli_full⟩

theorem abelianVarieties₁ (K : Known₁) : TheoremB 2 ∧ RationalSystemQuaternionicRealization ∧ NewformOccurs ∧ NewformQuaternion :=
  Hodge.abelianVarieties_of (Hodge.u1a 2) K.known'

end AbelianMotives.ClassicalResults₂
