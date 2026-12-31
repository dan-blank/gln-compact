import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Filter Topology
open ProPGrothendieck.NodalCurveReduction (IsResidueMap₂)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint PreservesValuationSubring₃)
section
variable (p : ℕ) [Fact p.Prime] {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] [TopologicalSpace E]
def pb (B : Finset K) : K[X] := ∏ b ∈ B, (X - C b)
variable {p} (e : K →+* Qb p) (ι : Qb p →+* Ω) (j : (Ω ≃ₐ[L] Ω) →* E) (q : E →* G0 p)
end
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
