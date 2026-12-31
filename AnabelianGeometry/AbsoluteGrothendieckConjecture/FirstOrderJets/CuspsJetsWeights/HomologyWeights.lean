import AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspsJetsWeights.JetFunctionals
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CuspsJetsWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Cap IsQuotientJetFunctional)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {ρ : H0 →* MulAut F}

theorem first_jet_map_mul_left {N V : Subgroup F} {f : F → ℂ_[p]} (hf : IsQuotientJetFunctional p N V 1 f) (v : F) (hv : v ∈ V) (y : F) :
    f (v * y) = f v + f y := by
  have := hf.1.2.2.2 [v] (by simpa using hv) rfl y
  simp only [dif, mul_one, one_mul, hf.1.2.1] at this
  linear_combination this

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CuspsJetsWeights
