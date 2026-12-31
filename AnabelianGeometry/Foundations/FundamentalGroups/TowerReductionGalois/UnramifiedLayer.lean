import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.LayerBijective
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.UnadjustedReductionSteps
import AnabelianGeometry.Foundations.Assembly.GoodReduction.KummerTowerDown
import AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem goodRed_red_eq_res {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (a : F) (h : a ∈ G.A) : G.red a = G.res ⟨a, h⟩ := by
  unfold GoodRed.red
  exact dif_pos h

end G
end PadicSections
