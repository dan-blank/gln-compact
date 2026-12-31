import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.LogarithmMatrixZeroBlocks

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable (p : ℕ) [Fact p.Prime] {B N : Type} [Field B] [NumberField B] [Field N] [Algebra B N]
def IsWeightVector₂ (lg : ℂ_[p] → ℂ_[p]) (z : (N ≃ₐ[B] N) →* Multiplicative ℤ_[p]) (a : (B →+* ℂ_[p]) → ℂ_[p]) : Prop := ∃ d, Fd p z d ∧
  ∀ x : 𝓞 B, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → algebraMap ℚ_[p] ℂ_[p] (om d (Ideal.span {x})).toAdd = ∑ τ, a τ * lg (τ x)
variable {p} {K Ω L M : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Field L] [NumberField L] [Field M] [Algebra L M] (h : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M))
end
end ProPGrothendieck.NumberFieldCase₂
