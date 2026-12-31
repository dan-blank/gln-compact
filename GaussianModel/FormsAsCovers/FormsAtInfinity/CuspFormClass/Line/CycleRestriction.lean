import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.DegreeOffBand

namespace FormsAsCovers.Infinity.True

open Grand Grand.Limit Filter Topology NumberField Tests Tests.Space Near Near.Copy
open FormsAsCovers.Graph (Pair IsDivisor IsGauss IsChains graph)
open FormsAsCovers.Tests.Flat (Label std frame seen)
open FormsAsCovers.Tests.Global (Charts space look columns)
open FormsAsCovers.Tube (view)
open MvPolynomial (X rename)
open scoped Matrix.Norms.Operator

section

variable {P Q Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Tests.Space P} {Z : Tests.Space Q} {e B D ξ η : P → ℝ}

theorem thom_mem {z ξ η : Q → ℝ} {Θ} (thom : IsThom Z k z ξ η Θ) {φ : P → Q} (off : ∀ p, z (φ p) = 0) {I : Ideal (Tests.Poly P)} (zero : X 0 ∈ I) :
    rename (· ∘ φ) Θ - Near.theta k (ξ ∘ φ) (η ∘ φ) ∈ I := by
  obtain ⟨γ, mem, -, rfl⟩ := thom
  have green : γ ∈ I.comap (rename fun v : Z.Div => v.1 ∘ φ) := Ideal.span_le.2 (by
    rintro _ ⟨v, ⟨c, l⟩, rfl⟩
    rwa [SetLike.mem_coe, Ideal.mem_comap, MvPolynomial.rename_X, show v.1 ∘ φ = 0 from funext fun p => by simpa [off] using l (φ p)]) mem
  rw [map_add, MvPolynomial.rename_rename, show rename (· ∘ φ) (Near.theta k ξ η) = Near.theta k (ξ ∘ φ) (η ∘ φ) by simp [Near.theta, geom], add_sub_cancel_left]
  exact green

end

variable {n N : ℕ} {P P' : Type} [Divisors P] [Divisors P'] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n] [NeZero N] {pr' : P' → Pair n}
  {S : Set P'}

end FormsAsCovers.Infinity.True
