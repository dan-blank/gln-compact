import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CompleteCurvesExistence

noncomputable section
namespace ProPGrothendieck.IR
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
section
variable (p : ℕ) [Fact p.Prime] {Q E K Ω : Type} [Group Q] [TopologicalSpace Q] [Group E] [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
def IsHyperbolicCurveGroup (P : Set ℕ) (𝓘 : Set (Set Q)) : Prop := ∃ (Ω₀ : Type) (_ : Field Ω₀) (_ : Algebra (PadicAlgCl p) Ω₀) (_ : IsAlgClosed Ω₀) (M : IntermediateField (PadicAlgCl p) Ω₀) (C : _) (h : Ge M →* Q), SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h
variable {p} (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {J : Set Q} (l : ProPLevel p J)
end
end ProPGrothendieck.IR
