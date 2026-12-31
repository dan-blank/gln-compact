import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.PolynomialValuation
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace KummerOrderDivisibility

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem tw_alg : Algebra.IsAlgebraic L (twT k L A l S) := by
  have := isGalois_proLTower k L A l S
  infer_instance

def below (W : towerPlace k L A l S) : HPlace k L :=
  ⟨W.1.comap (algebraMap L (twT k L A l S)), fun c => W.2.2 c, valuationSubring_comap_ne_top_of_isAlgebraic tw_alg W.1 W.2.1⟩

theorem below_eq (W : towerPlace k L A l S) : W.1.comap (algebraMap L (twT k L A l S)) = (below W).1 := rfl

end KummerOrderDivisibility
end G
end PadicSections
