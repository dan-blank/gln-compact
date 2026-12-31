import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.LocalTheoremStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Sec_Cut : Prop := ∀ (X : Base p) (A : ClosedSurfaceGroupGalois.L0.Arith X) (T : ClosedSurfaceTowers.CrossedProductTowers.Pre A),
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (s : G3 →* ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct A), IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧ Continuous s ∧
      ∀ σ : G3, (((s σ).right : A.G1) : padicAbsGaloisGroup p) = σ
def Trf_Cut : Prop := ∀ (X X' : Base p) (A : ClosedSurfaceGroupGalois.L0.Arith X) (A' : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Arith X') (φ : X.F ≃* X'.F),
    Continuous φ → (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (τ : A.G1) (τ' : A'.G1),
      (τ : padicAbsGaloisGroup p) ∈ U → (τ' : padicAbsGaloisGroup p) = τ → ∃ u : X'.F, ∀ y : X.F, φ (A.ρ1 τ y) = u * A'.ρ1 τ' (φ y) * u⁻¹) →
    (∀ T : ClosedSurfaceTowers.CrossedProductTowers.Pre A, T.Tower → ∃ T' : AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.Pre A', T'.Tower) ∧ (ClosedSurfaceTowers.Pts A → AbsoluteGrothendieck.ClosedSurfaceTowers.Pts A')
def Dsc_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ3 : G3 →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → 2 ≤ g → SmoothCurveNoNode.Sct π (MulEquiv.refl π.ker) ρ3 →
    IsCurve1 p ρ3 (Fin.elim0 : Fin 0 → π.ker) g → CrossedProductExtension.IsCurveE p π.ker.subtype π (Fin.elim0 : Fin 0 → π.ker) g
def Dsc_Of : Prop := CurveGroupIsomorphisms.Desc p True → Dsc_Cut p
def Conv_Of : Prop := AbsoluteGrothendieck.ClosedSurfaceTowers.N.SmoothCurveGroupNoNode p → LocalConverseProPExtension p

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct
