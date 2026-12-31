import AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Statement

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions.T1
def MonodromyConditionNecessary : Prop := K.ForallGroupExtensionData fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π _ _ => ∀ l, SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ {{1}} j π → LayerTracesOfCompleteCurves (fun _ _ a => a) p j π
end ProPGrothendieck.MonodromyTensorLemmas
