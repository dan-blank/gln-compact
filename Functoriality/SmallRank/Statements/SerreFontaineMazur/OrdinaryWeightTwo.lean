import Mathlib
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
import Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain Filter
open scoped Pointwise
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F]
def IsForm (φ : GT.G F → ℂ) : Prop := GT.IsCusp φ ∧ (∀ z g, φ (GT.diag z z * g) = φ g) ∧ (∀ w hw, IsLowestWeightTwoAt φ w hw) ∧
  ∀ v, IsOpen {k | ∀ g, φ (g * GT.jFin v k) = φ g}
def IsSphericalHeckeEigenvector (φ : GT.G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) (c : ℂ) : Prop :=
  (∀ (k : GL (Fin 2) (v.adicCompletionIntegers F)) g,
    φ (g * GT.jFin v (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g) ∧
  ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → ∀ g, GT.heckeT v ϖ φ g = c * φ g
variable (F) in
abbrev Γ : Type := Gal(AlgebraicClosure F/F)
variable (F) in
def Splits (p : ℕ) : Prop := ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal →
  Ideal.absNorm v.asIdeal = p ∧ (p : 𝓞 F) ∉ v.asIdeal ^ 2
def Ordinary {A : Type} [Field A] (p : ℕ) (ρ : Γ F →* GL (Fin 2) A) (far : A → Prop) : Prop :=
  ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsMaximal → (p : 𝓞 (AlgebraicClosure F)) ∈ P → ∃ X : GL (Fin 2) A,
    (∀ σ : Γ F, σ • P = P → (X * ρ σ * X⁻¹).val 1 0 = 0) ∧
    (∀ σ : Γ F, (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ P) → (X * ρ σ * X⁻¹).val 1 1 = 1) ∧
    ∃ σ : Γ F, σ • P = P ∧ far ((X * ρ σ * X⁻¹).val 1 1 ^ 2)
def Large {p : ℕ} (r : Γ F →* GL (Fin 2) (ZMod p)) : Prop := IsOpen (r.ker : Set (Γ F)) ∧
  ∀ s : GL (Fin 2) (ZMod p), s.val.det = 1 → s ∈ r.range
end TotallyRealModularity
