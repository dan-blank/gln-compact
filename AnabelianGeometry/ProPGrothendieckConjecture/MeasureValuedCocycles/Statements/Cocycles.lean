import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
def CMFieldHalfPlacesSuffice : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (P E P' E' : Type) [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E']
  (n : ℕ) (s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (n + 2))) (M : MarkedFreeProPExtension (cy p K Ω) s P E) (M' : MarkedFreeProPExtension (cy p K Ω) s P' E') (l : Fin (n + 2) → ℤ_[p])
  (F : IntermediateField K Ω) [NumberField F] [IsCMField F], F.fixingSubgroup ≤ s.ker → (∀ g i, l (s g i) = l i) →
  (∀ v : Ideal (𝓞 (maximalRealSubfield K)), v.IsMaximal → (p : 𝓞 (maximalRealSubfield K)) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), w.IsMaximal ∧
    (w.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v ∧
    J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ Loc M M' l J) → One M M' l
def OpenSubgroupGaloisLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (U : OpenSubgroup (Ω ≃ₐ[K] Ω))
  (ψ : U →* Multiplicative ℤ_[p]) (q : Ideal (𝓞 Ω)), Continuous ψ → q.IsMaximal → (p : 𝓞 Ω) ∉ q → ∀ g : U, g.1 ∈ q.inertia (Ω ≃ₐ[K] Ω) → ψ g = 1
end ProPGrothendieck.MeasureValuedCocycles
