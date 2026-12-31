import AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialMap

namespace ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial Five ThetaGeometricPoints HomogeneousLocalization

variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]

noncomputable def projOverSpec : Over (Spec (.of K)) :=
  Over.mk (Proj.toSpecZero 𝒜 ≫ specMap (algebraMap K (𝒜 0)))

section
variable {𝒜} {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m)

noncomputable def projOverSpecAwayInclusion : Spec (.of (Away 𝒜 f)) ⟶ (projOverSpec 𝒜).left := Proj.awayι 𝒜 f hf hm

instance : IsOpenImmersion (projOverSpecAwayInclusion hf hm) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι 𝒜 f hf hm))

end

variable {𝒜} {π : MvPolynomial ι K →ₐ[K] A}
  (h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι K, p.IsHomogeneous n ∧ π p = a)
include h

end ThetaAlgebraization
