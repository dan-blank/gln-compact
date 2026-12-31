import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.ExtensionByZero

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def restrictedEigenHoms {H0 H2 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) {D : Subgroup F} (ρ2 : H2 →* MulAut D) (U' : Subgroup D)
    (HU : Subgroup (padicInertiaSubgroup p)) : Set (U' → ℂ_[p]) :=
  {ψ | ∃ k : ℤ, isCyclotomicEigenHom p ρ2 U' HU k ψ ∧ (ψ ≠ 0 → ∃ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p))
    (Ψ : V → ℂ_[p]), IsOpen (V : Set F) ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ Ψ ≠ 0 ∧
      isCyclotomicEigenHom p ρ V H k Ψ)}

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
