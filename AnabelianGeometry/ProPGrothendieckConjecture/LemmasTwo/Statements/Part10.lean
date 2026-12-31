import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicFibreExtension

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def ForallCuspPreservingActions (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E], CuspidalExtension.ProPSurfaceGroup p g n P → (P →ₜ* E) → (E →ₜ* (Ω ≃ₐ[K] Ω)) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) (j : P →ₜ* E) (π : E →ₜ* (Ω ≃ₐ[K] Ω)), p ≠ 2 → 2 ≤ 2 * g + n → Injective j → Surjective π → (∀ e, π e = 1 ↔ ∃ q, j q = e) → (∀ e, ∀ x ∈ ⋃₀ CuspGroups₄ S, e * j x * e⁻¹ ∈ j '' ⋃₀ CuspGroups₄ S) → T p g (n + 1) K Ω P E S j π
section
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ)
def nm (ι : PadicAlgCl p →+* ℂ) (u : ℤ_[p]ˣ) : ℝ := ‖ι (algebraMap ℚ_[p] _ (u : ℤ_[p]))‖
def IsTrivialOrChiOnInertia : Prop := ∀ ι, ∃ m ≤ 1, ∀ᶠ z in 𝓝 1, z ∈ PairsOverPlace (MonoidHom.id _) ι → z.2 ∈ padicInertiaSubgroup p → η z.1 = cy p K Ω z.1 ^ m
def DominatesAtConjugates : Prop := ∀ (T : Finset (RingAut Ω)), ∀ U ∈ 𝓝 (1 : Ω ≃ₐ[K] Ω), ∃ ι g, 1 < nm ι (cyclotomicCharacter Ω p g) ∧ ∀ τ ∈ T, ∃ σ ∈ U, σ.toRingEquiv = τ * g * τ⁻¹ ∧ nm ι (cyclotomicCharacter Ω p g) ≤ nm ι (η σ)
end
def EtaNormClaim : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ), p ≠ 2 → Continuous η → IsTrivialOrChiOnInertia η → DominatesAtConjugates η → ∀ᶠ σ in 𝓝 1, η σ = cy p K Ω σ
end ProPGrothendieck.MotivicMarkedExtensions.X
