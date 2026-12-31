import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField Filter Topology
section
variable (p : ℕ) {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] [TopologicalSpace E] (j : (Ω ≃ₐ[L] Ω) →* E)
variable (K) in
abbrev RatFuncAlgebraicClosure₃ : Type := AlgebraicClosure (RatFunc K)
variable (k : Type) [Field k] [Algebra k K]
variable {k} (S : Finset k) (x : K)
end
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
