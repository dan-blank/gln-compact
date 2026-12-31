import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.FlagSums
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NoUnitVectorIsJump {F : Type} [Group F] [TopologicalSpace F] {k R : ℕ} (c : Fin k → F) {V : Type}
    [MulAction F V] (r : Fin R → V) (ωs : Fin k × Bool → Fin R) (xs : Fin k × Bool → F) : Prop :=
  ∀ s0, ¬ ∃ h : Fin R → F → ZMod p, (∀ ω, isLocallyConstantHomZMod p (stabilizer F (r ω)) (h ω)) ∧ ∀ s,
    h (ωs (s, true)) ((xs (s, true))⁻¹ * c s * xs (s, true)) -
      h (ωs (s, false)) ((xs (s, false))⁻¹ * c s * xs (s, false)) = if s = s0 then 1 else 0

end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
