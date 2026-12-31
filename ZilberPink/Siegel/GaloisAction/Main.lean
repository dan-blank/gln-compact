import ZilberPink.Siegel.GaloisAction.MarkingsExistence
import ZilberPink.Siegel.AlgebraicityStatements
import ZilberPink.Siegel.ThetaHeightComparison.Defs
set_option autoImplicit false

namespace SiegelZilberPink.ThetaGaloisAction

theorem galoisMarkingExists_of_thetaPointConjugation (l1 : L1) (l2 : L2) (hB : ThetaBaseExists) (hC : ThetaPointConjugation) : GaloisMarkingExists := gal1 l1 l2 hB hC
theorem galoisMarkingComposition_of_lemmas (l1 : L1) (l2 : L2) : GaloisMarkingComposition := galoisMarkingComposition_holds_of_lemmas l1 l2
theorem galoisMarkingTransfer_of_markingExists (l1 : L1) (l2 : L2) (h : GaloisMarkingExists) : GaloisMarkingTransfer := fun _ _ τ τ' u hm N hN τ₁ h₁ =>
  exists_marking_congruent_mod l1 l2 h τ τ' u hm N hN τ₁ h₁
end SiegelZilberPink.ThetaGaloisAction
