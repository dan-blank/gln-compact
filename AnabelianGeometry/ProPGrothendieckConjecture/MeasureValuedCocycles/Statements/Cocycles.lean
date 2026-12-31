import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
section
variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [TopologicalSpace G] (χ : G →* ℤ_[p]ˣ)
def IsMeasureCocycle₂ {j : ℕ} (m : G → ∀ k, LC p j k → ZMod (p ^ k)) : Prop := (∀ g, IsPadicMeasure (m g)) ∧ (∀ g k r, m g k (LocallyConstant.const _ r) = 0) ∧
  (∀ k φ, IsLocallyConstant fun g => m g k φ) ∧
    ∀ g h k φ ψ, IsTwistedPullback₂ (χ g : ℤ_[p]) (fun t => (χ g : ℤ_[p]) * t) φ ψ → m (g * h) k φ = m g k φ + m h k ψ
end
def CMFieldHalfPlacesSuffice : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (P E P' E' : Type) [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E']
  (n : ℕ) (s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (n + 2))) (M : MarkedFreeProPExtension (cy p K Ω) s P E) (M' : MarkedFreeProPExtension (cy p K Ω) s P' E') (l : Fin (n + 2) → ℤ_[p])
  (F : IntermediateField K Ω) [NumberField F] [IsCMField F], F.fixingSubgroup ≤ s.ker → (∀ g i, l (s g i) = l i) →
  (∀ v : Ideal (𝓞 (maximalRealSubfield K)), v.IsMaximal → (p : 𝓞 (maximalRealSubfield K)) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), w.IsMaximal ∧
    (w.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v ∧
    J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ Loc M M' l J) → One M M' l
def OpenSubgroupGaloisLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (U : OpenSubgroup (Ω ≃ₐ[K] Ω))
  (ψ : U →* Multiplicative ℤ_[p]) (q : Ideal (𝓞 Ω)), Continuous ψ → q.IsMaximal → (p : 𝓞 Ω) ∉ q → ∀ g : U, g.1 ∈ q.inertia (Ω ≃ₐ[K] Ω) → ψ g = 1
def W2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (U : Subgroup (Ω ≃ₐ[K] Ω)) (j : ℕ)
  (m : U → ∀ k, LC p j k → ZMod (p ^ k)), IsOpen (U : Set (Ω ≃ₐ[K] Ω)) → IsMeasureCocycle₂ ((cy p K Ω).comp U.subtype) m →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∀ x : U, x.1 ∈ w.inertia (Ω ≃ₐ[K] Ω) → cy p K Ω x = 1 → ∀ k φ, m x k φ = 0) →
  ∀ x : U, cy p K Ω x = 1 → ∀ k φ, m x k φ = 0
end ProPGrothendieck.MeasureValuedCocycles
