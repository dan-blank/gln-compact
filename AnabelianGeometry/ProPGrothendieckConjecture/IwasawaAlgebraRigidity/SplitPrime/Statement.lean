import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.InfinitelyManyConjugates
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ThreePoints

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen.A
open NumberField MulAction ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification IntermediateField
open scoped Pointwise
section
variable (p : ℕ) [Fact p.Prime] (K M : Type) [Field K] [Field M] [Algebra K M]
def PrimeSplitsCompletely : Prop := ∀ (ι : K →+* PadicAlgCl p) a, ι a ∈ Set.range (algebraMap ℚ_[p] _)
def PrimeToPLocalClosure : Subgroup (M ≃ₐ[K] M) := (Subgroup.closure {g | (∃ x : Ideal (𝓞 M), RestrictedRamification.IsPlaceOver₃ p x ∧ g • x = x) ∧ (∀ z : M, z ^ p = 1 → g z = z) ∧ ∀ V : OpenNormalSubgroup (M ≃ₐ[K] M), ∃ n, ¬ p ∣ n ∧ g ^ n ∈ V}).topologicalClosure
variable {K M}
def Kx (σ : (M ≃ₐ[K] M) → (M ≃ₐ[K] M)) : Prop := ∀ x : Ideal (𝓞 M), RestrictedRamification.IsPlaceOver₃ p x → ∃ g : M ≃ₐ[K] M, ∀ u, σ u • g • x = g • x ↔ u • x = x
def DifferByInnerOnSubfield (σ τ : (M ≃ₐ[K] M) → (M ≃ₐ[K] M)) : Prop := ∃ g, ∀ u, (σ u)⁻¹ * (g * τ u * g⁻¹) ∈ PrimeToPLocalClosure p K M
variable (K M)
def CommutativeOfExponentPredP : Prop := PrimeSplitsCompletely p K → ∀ σ τ : (M ≃ₐ[K] M) ≃ₜ* (M ≃ₐ[K] M), (Nonempty (K ≃+* ℚ) → Kx p σ) ∧ (Kx p σ → DifferByInnerOnSubfield p σ^[p - 1] id ∧ (Kx p τ → DifferByInnerOnSubfield p (σ ∘ τ) (τ ∘ σ)))
end
def A0 : Prop := ForAllKummerExtensionData fun p _ K M _ _ _ => PrimeToPLocalClosure p K M = ⊥ → CommutativeOfExponentPredP p K M
def A1 : Prop := RestrictedRamification.ForallUnramifiedSubfields fun p _ _ K _ _ _ _ M => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → CommutativeOfExponentPredP p K M
def ForallGeometricallyProPGroups (T : ∀ (p : ℕ) [Fact p.Prime] (Ω E : Type) [Field Ω] [CharZero Ω] (t : Ω) (M : IntermediateField ℚ (algebraicClosure ℚ Ω)) [Group E] [TopologicalSpace E],
    ((Ω ≃ₐ[ℚ⟮t⟯] Ω) →* E) → (E →* (M ≃ₐ[ℚ] M)) → Prop) : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (Ω E : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : Ω) [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] C (M : IntermediateField ℚ (algebraicClosure ℚ Ω))
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* E) (π : E →* (M ≃ₐ[ℚ] M)), p ≠ 2 → p ∣ m → m ≠ 0 → HyperbolicCurves.IsThreePointSet (K := ℚ) t C →
    M = NumberFieldCase₂.MaxUnramifiedOutside {v | (m : 𝓞 ℚ) ∈ v} ⊥ ∨ M = NumberFieldCase₂.SolublePart (NumberFieldCase₂.MaxUnramifiedOutside {v | (m : 𝓞 ℚ) ∈ v} ⊥) → Continuous j → Function.Surjective j → j.ker ⊓ Ge ℚ⟮t⟯ = (NuS ℚ⟮t⟯ C {p}).map (Ge ℚ⟮t⟯).subtype →
    π.ker = (Ge ℚ⟮t⟯).map j → (∀ s (a : M), (π (j s) a).1.1 = s a.1.1) → T p Ω E t M j π
def IsAnharmonicTimesGalois {Ω E : Type} [Field Ω] [CharZero Ω] {t : Ω} [Group E] (j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* E) (z : E → E) (R : E → E → Prop) : Prop := ∃ θ : Ω ≃+* Ω,
  θ t ∈ ({t, 1 - t, t⁻¹, 1 - t⁻¹, (1 - t)⁻¹, (1 - t⁻¹)⁻¹} : Set Ω) ∧ ∀ u ∈ Ge ℚ⟮t⟯, ∀ v ∈ Ge ℚ⟮t⟯, (∀ x, v (θ x) = θ (u x)) → R (z (j u)) (j v)
def B0 : Prop := ForallGeometricallyProPGroups fun p _ _ E _ _ _ _ _ _ j _ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ z : E ≃ₜ* E, IsAnharmonicTimesGalois j z Eq
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen.A
