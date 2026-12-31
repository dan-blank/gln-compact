import AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Contraction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Theorems


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts

theorem Gluing.loopOrders : Gluing.LoopOrders := AbsoluteGrothendieck.ProfiniteNodalTheorem.prescribedCuspOrders_holds

theorem contraction : Contraction := contraction_of Gluing.loopOrders

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
