import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.LogarithmMatrixZeroBlocks

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable (p : ℕ) [Fact p.Prime] {B N : Type} [Field B] [NumberField B] [Field N] [Algebra B N]
def IsWeightVector₂ (lg : ℂ_[p] → ℂ_[p]) (z : (N ≃ₐ[B] N) →* Multiplicative ℤ_[p]) (a : (B →+* ℂ_[p]) → ℂ_[p]) : Prop := ∃ d, Fd p z d ∧
  ∀ x : 𝓞 B, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → algebraMap ℚ_[p] ℂ_[p] (om d (Ideal.span {x})).toAdd = ∑ τ, a τ * lg (τ x)
def P3 (M : Type) [Field M] : Prop := ∃ w : Fin 3 → Ideal (𝓞 M), Function.Injective w ∧ ∀ i, (w i).IsMaximal ∧ (p : 𝓞 M) ∈ w i
def MaxUnramifiedOutside (S : Set (Ideal (𝓞 B))) (E : IntermediateField B N) : IntermediateField B N := IntermediateField.fixedField
  (⨆ (w : Ideal (𝓞 N)) (_ : w.IsMaximal ∧ w.comap (algebraMap (𝓞 B) (𝓞 N)) ∉ S), w.inertia (N ≃ₐ[B] N) ⊓ E.fixingSubgroup)
def SolublePart (M : IntermediateField B N) : IntermediateField B N := sSup {F | F ≤ M ∧ FiniteDimensional B F ∧ IsGalois B F ∧ Group.IsSolvable (F ≃ₐ[B] F)}
variable {p} {K Ω L M : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Field L] [NumberField L] [Field M] [Algebra L M] (h : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[L] M))
end
def SolubleExtensionThreePlaces (p : ℕ) [Fact p.Prime] : Prop := ∀ (N : Type) [Field N] [Algebra ℚ N] [IsAlgClosure ℚ N], P3 p (SolublePart (MaxUnramifiedOutside {v | (p : 𝓞 ℚ) ∈ v} (⊥ : IntermediateField ℚ N)))
end ProPGrothendieck.NumberFieldCase₂
