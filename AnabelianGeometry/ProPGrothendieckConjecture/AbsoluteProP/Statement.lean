import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField Filter Topology
section
variable (p : ℕ) {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] [TopologicalSpace E] (j : (Ω ≃ₐ[L] Ω) →* E)
def PuncturedLineProPKernel (t : Ω) (f : K[X]) : Subgroup (Ω ≃ₐ[K⟮t⟯] Ω) := (MaxProPUnramifiedKernel K⟮t⟯ {U | U.valuation (aeval (AdjoinSimple.gen K t) f) ≠ 1} p).map (Ge _).subtype
variable (K) in
abbrev RatFuncAlgebraicClosure₃ : Type := AlgebraicClosure (RatFunc K)
variable (K) in
def tt : RatFuncAlgebraicClosure₃ K := algebraMap (RatFunc K) _ RatFunc.X
abbrev GeometricProPGroup (f : K[X]) : Type := (RatFuncAlgebraicClosure₃ K ≃ₐ[K⟮tt K⟯] RatFuncAlgebraicClosure₃ K) ⧸ (PuncturedLineProPKernel p (tt K) f).normalCore
variable (k : Type) [Field k] [Algebra k K]
variable {k} (S : Finset k) (x : K)
end
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
