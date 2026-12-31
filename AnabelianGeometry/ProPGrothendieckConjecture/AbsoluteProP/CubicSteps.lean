import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Filter Topology
open ProPGrothendieck.NodalCurveReduction (IsResidueMap₂)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint PreservesValuationSubring₃)
section
variable (k : Type) [Field k]
def jj : RatFuncAlgebraicClosure₃ k := (tt k ^ 2 - tt k + 1) ^ 3 / (tt k * (1 - tt k)) ^ 2
abbrev CubicJLineGaloisGroup : Type := RatFuncAlgebraicClosure₃ k ≃ₐ[k⟮jj k⟯] RatFuncAlgebraicClosure₃ k
variable {k} {p : ℕ} [Fact p.Prime] (ι : Qb p →+* RatFuncAlgebraicClosure₃ k) (a : Fin 3 → Qb p)
end
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
