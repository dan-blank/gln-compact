import AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.PolarisedTori
noncomputable section
namespace HilbertEigenformVarieties
section
open scoped Classical ComplexConjugate NumberField
open NumberField IsDedekindDomain Matrix
abbrev FinitePrime₅ (F : Type) [Field F] := HeightOneSpectrum (𝓞 F)
variable (F : Type) [Field F] [NumberField F]
variable {F}
def residueFieldSize₂ (v : FinitePrime₅ F) : ℕ := Ideal.absNorm v.asIdeal
end
section
open scoped Classical ComplexConjugate NumberField
open NumberField IsDedekindDomain Matrix
def Fr (V : ValuationSubring Qb) (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ x : Qb, ∃ y : Qb, (y : ℂ) = σ x ∧ (x ∈ V ↔ y ∈ V) ∧ (x ∈ V → V.valuation (y - x ^ q) < 1)
end
section
open scoped Classical ComplexConjugate NumberField
open NumberField IsDedekindDomain Matrix
variable {F : IntermediateField ℚ Qb} [NumberField F] (W : WeierstrassCurve F)
def ValuationLiesOverPrime (V : ValuationSubring Qb) (v : FinitePrime₅ F) : Prop := ∀ x : 𝓞 F, x ∈ v.asIdeal ↔ V.valuation ((x : F) : Qb) < 1
end
end HilbertEigenformVarieties
