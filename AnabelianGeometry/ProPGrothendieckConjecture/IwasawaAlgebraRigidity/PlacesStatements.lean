import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification Module Filter
open scoped Pointwise
section
variable (p : ℕ) [Fact p.Prime] {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {r : ℕ}
abbrev IwasawaAlgebra₂ (r : ℕ) : Type := MvPowerSeries (Fin r) ℤ_[p]
def PPowerOrderCharacters (G : Type) [Group G] [TopologicalSpace G] : Set (G →* ℂ_[p]) := {θ | IsLocallyConstant θ ∧ ∃ k, θ ^ p ^ k = 1}
variable {p}
def TwistedContinuousCocycles (θ : G → ℂ_[p]) : Submodule ℂ_[p] (G → ℂ_[p]) := Submodule.span _ {c | Continuous c ∧ ∀ u v, c (u * v) = c u + θ u * c v}
variable (χ : G →* ℤ_[p]ˣ)
def xc (u : G) : ℂ_[p] := algebraMap ℚ_[p] _ (χ u : ℤ_[p])
def L1 (h : ℕ) : Prop := (ContinuousCharactersModN p G).Finite ∧ (∃ u, χ u ≠ 1) ∧ finrank ℂ_[p] (TwistedContinuousCocycles (xc χ)) = h + 2 ∧ ∀ θ ∈ PPowerOrderCharacters p G, finrank ℂ_[p] (TwistedContinuousCocycles θ) = h + 1 ∧ (θ ≠ 1 → finrank ℂ_[p] (TwistedContinuousCocycles (xc χ * ⇑θ)) = h + 1)
variable (S : Set X)
variable (σ : G → G)
end
def ForallOpenGaloisSubgroups (T : ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace G] [MulAction G X], (G →* ℤ_[p]ˣ) → Set X → Subgroup G → Prop) : Prop := ForAllKummerExtensionData fun p _ K M _ _ _ =>
  ∀ U : OpenSubgroup (M ≃ₐ[K] M), (∀ g ∈ U, ∀ z : M, z ^ p = 1 → g z = z) → T p (M ≃ₐ[K] M) (Ideal (𝓞 M)) (cy p K M) {x | IsPlaceOver₃ p x} U.toSubgroup
def A1 : Prop := ForallOpenGaloisSubgroups fun _ _ G _ _ _ _ χ S U => ∀ x ∈ S, ∃ h ≥ 2, ∀ H ≤ U ⊓ stabilizer G x, IsClosed (H : Set G) → ∀ n ≠ 0, n = H.relIndex (U ⊓ stabilizer G x) → L1 (χ.comp H.subtype) (h * n)
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
