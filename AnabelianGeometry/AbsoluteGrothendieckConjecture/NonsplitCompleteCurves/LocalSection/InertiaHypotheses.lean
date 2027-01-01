import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.InertiaWeights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TheoremsFromClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.SplitCaseHypotheses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.HodgeTate
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GaloisAction

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

def lc_X (π : E →* Γ) (hπ : Continuous π) (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ : InertiaOfOpenSubgroup p G3 →* MulAut π.ker) {g : ℕ}
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (h : (GalHypS p (InertiaOfOpenSubgroup p G3) π.ker ρ ∧ SurfSys p ⊤ g a b ∧ AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) ∧ OnlyWeightsZeroOne p ρ) :
    AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base p :=
  { H0 := InertiaOfOpenSubgroup p G3, F := π.ker, iC := InertiaExtension.compactSpace_ker_galois_extension p π hπ, ρ := ρ, g := g, α := a, β := b,
    hyp := h.1, w01 := h.2 }
end

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
