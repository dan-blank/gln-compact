import AbelianVarieties.ThetaFunctions.Algebraization.Defs
import AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialMap

namespace ThetaAlgebraization

open CategoryTheory AlgebraicGeometry MvPolynomial Five ThetaGeometricPoints Topology

variable {K : Type} [Field K]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Tor (e : Qb →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι] (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  uniformizationImmersion : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  cpt : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → Qb), f z = c • fun i => e (y i)

end ThetaAlgebraization
