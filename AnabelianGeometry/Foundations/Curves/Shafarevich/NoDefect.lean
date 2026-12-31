import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement
import AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.RankOne
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegree
import AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.UniformizerLemmas

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V _root_.PadicSections.K IsLocalRing

theorem sum_negPart_mapDomain {α β : Type} [DecidableEq β] (ρ : α → β) (D : α →₀ ℤ) (hinj : Set.InjOn ρ D.support) :
    (D.mapDomain ρ).support.sum (fun W => max (-(D.mapDomain ρ W)) 0) =
      D.support.sum (fun V => max (-(D V)) 0) := by
  rw [Finsupp.mapDomain_support_of_injOn D hinj, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [Finsupp.mapDomain_apply' (D.support : Set α) D subset_rfl hinj hV]

variable {E L Fb : Type} [Field E] [Field L] [Algebra E L] {u : ValuationSubring E} [Field Fb]
  [Algebra (ResidueField u) Fb]

theorem redDiv2_eq (G : GoodRed E u L Fb) (h : G.DegreeOnePlaceReductionUnique) (hdeg : ∀ V : HPlace E L, V.deg = 1)
    (D : HDiv E L) : G.redDiv2 h D = D.mapDomain (fun V => G.redPt2 h V (hdeg V)) := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.mapDomain]
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [dif_pos (hdeg V)]
  rfl

end PadicSections.G.ReductionWithoutDefect
