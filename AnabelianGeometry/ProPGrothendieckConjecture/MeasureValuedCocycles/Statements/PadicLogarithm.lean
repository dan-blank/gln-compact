import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime]
def IsPadicLogOnNormOne (lg : ℂ_[p] → ℂ_[p]) : Prop := (∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → lg (u * v) = lg u + lg v) ∧
  ∀ u, ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) → ‖lg u - (u - 1)‖ ≤ p * ‖u - 1‖ ^ 2
def IsFiniteRankAdditiveMap {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) (f : G → ℂ_[p]) : Prop := IsOpen (U : Set G) ∧ ContinuousOn f U ∧
  (∀ g ∈ U, ∀ h ∈ U, f (g * h) = f g + f h) ∧ ∃ S : Submodule ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] S ∧ ∀ g ∈ U, f g ∈ S
variable {Ω : Type} [Field Ω]
def IsPlaceOfEmbedding₃ (τ : Ω →+* ℂ_[p]) (w : Ideal (𝓞 Ω)) : Prop := ∀ z : 𝓞 Ω, z ∈ w ↔ ‖τ z‖ < 1
def IsComplexConjugationMap (c : Ω → Ω) : Prop := ∃ φ : Ω →+* ℂ, ∀ z, φ (c z) = starRingEnd ℂ (φ z)
def wt (N : ℕ) (a b : ZMod N) : ℤ := ((a.val + b.val + (-(a + b)).val : ℕ) / N : ℕ)
variable [Algebra ℚ Ω]
def IsAdditiveCharacterType (a : ((Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) → (Ω →+* ℂ_[p]) → ℂ_[p]) : Prop := ∀ U f, IsFiniteRankAdditiveMap U f →
  (∀ (c : ℂ_[p]) f', IsFiniteRankAdditiveMap U f' → a (c • f + f') = c • a f + a f') ∧ (a f = 0 → ∀ g ∈ U, f g = 0) ∧
  (∀ (g : Ω ≃ₐ[ℚ] Ω) τ, a (fun x => f (g⁻¹ * x * g)) τ = a f (τ.comp g)) ∧
  (∀ τ w (J : Subgroup (Ω ≃ₐ[ℚ] Ω)), IsPlaceOfEmbedding₃ τ w → J.relIndex (MulAction.stabilizer _ w) ≠ 0 → (∀ g ∈ J, g ∈ U → f g = 0) → a f τ = 0) ∧
  ∀ n : (Ω →+* ℂ_[p]) → ℤ, (∀ τ, a f τ = n τ) → ∃ k, ∀ τ (c : Ω ≃ₐ[ℚ] Ω), IsComplexConjugationMap c → n τ + n (τ.comp c) = k
variable {P : Type} [Group P] [TopologicalSpace P] (A : FreePair₂ p P)
def FreePair₂.cm : P := A.x (ofAdd 1) * A.y (ofAdd 1) * (A.x (ofAdd 1))⁻¹ * (A.y (ofAdd 1))⁻¹
def FreePair₂.IsNormalisedCrossedHom (u v : ℂ_[p]) (φ : P → ℂ_[p]) : Prop := ∃ ψ : P →* ℂ_[p], IsLocallyConstant ψ ∧ ψ (A.x (ofAdd 1)) = u ∧ ψ (A.y (ofAdd 1)) = v ∧
  Continuous φ ∧ (∀ g h, φ (g * h) = φ g + ψ g * φ h) ∧ φ A.cm = 1
def FreePair₂.IsNormalisedAction₂ (U : Subgroup (Ω ≃ₐ[ℚ] Ω)) (ρ : (Ω ≃ₐ[ℚ] Ω) → MulAut P) : Prop := IsOpen (U : Set (Ω ≃ₐ[ℚ] Ω)) ∧ (∀ g ∈ U, ∀ h ∈ U, ρ (g * h) = ρ g * ρ h) ∧
  ∃ f : (Ω ≃ₐ[ℚ] Ω) → P, ContinuousOn f U ∧ ∀ g ∈ U, A.IsNormalisedAutomorphism (ρ g, cy p ℚ Ω g) (f g)
def FreePair₂.HasCarryWeights (ρ : (Ω ≃ₐ[ℚ] Ω) → MulAut P) : Prop := ∀ (lg : ℂ_[p] → ℂ_[p]) (n : ℕ), IsPadicLogOnNormOne lg → ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ n) ∧
  ∀ (a b : ZMod (p ^ n)) (φ : (ZMod (p ^ n))ˣ → P → ℂ_[p]) (c : (ZMod (p ^ n))ˣ → ℂ_[p]), a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
    (∀ r : (ZMod (p ^ n))ˣ, A.IsNormalisedCrossedHom (ζ ^ (r.1 * a).val) (ζ ^ (r.1 * b).val) (φ r)) →
    (∀ g, PadicInt.toZModPow n (cy p ℚ Ω g : ℤ_[p]) = 1 → ∑ r, c r * lg (φ r (ρ g A.cm)) = 0) → ∑ r, c r * (wt _ (r.1 * a) (r.1 * b) - 1 : ℤ) = 0
variable {K E : Type} [Field K] [Algebra ℚ K] [Algebra K Ω] [IsScalarTower ℚ K Ω] [Group E] [TopologicalSpace E] {n : ℕ}
  {s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (n + 2))}
def Gd (M : MarkedFreeProPExtension (cy p K Ω) s P E) : Prop := ∃ (A : FreePair₂ p P) (ρ : (Ω ≃ₐ[ℚ] Ω) → MulAut P) (U : Subgroup (Ω ≃ₐ[K] Ω)), A.x = M.c 0 ∧ A.y = M.c 1 ∧
  A.IsNormalisedAction₂ ⊤ ρ ∧ A.HasCarryWeights ρ ∧ IsOpen (U : Set (Ω ≃ₐ[K] Ω)) ∧ ∀ e, M.π e ∈ U → ∃ q, ∀ r, e * M.j r * e⁻¹ = M.j (q * ρ ((M.π e).restrictScalars ℚ) r * q⁻¹)
end
def PadicLogExistenceAndContinuity : Prop := ∀ (p : ℕ) [Fact p.Prime], (∃ lg : ℂ_[p] → ℂ_[p], IsPadicLogOnNormOne lg) ∧ ∀ lg : ℂ_[p] → ℂ_[p], IsPadicLogOnNormOne lg → ContinuousOn lg {u | ‖u‖ = 1} ∧
  (∀ u, ‖u‖ = 1 → (lg u = 0 ↔ IsOfFinOrder u)) ∧ (∀ (σ : ℂ_[p] →+* ℂ_[p]) u, (∀ z, ‖σ z‖ = ‖z‖) → ‖u‖ = 1 → lg (σ u) = σ (lg u)) ∧
  ∀ (S : Subalgebra ℚ_[p] ℂ_[p]) u, FiniteDimensional ℚ_[p] S → u ∈ S → ‖u‖ = 1 → lg u ∈ S
def LA : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (lg : ℂ_[p] → ℂ_[p]) (A : 𝓞 K → ℂ_[p]), IsPadicLogOnNormOne lg →
  (∀ x y, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → IsNonzeroCoprimeIdeal p (Ideal.span {y}) → A (x * y) = A x + A y) →
  (∀ ε > 0, ∃ M : ℕ, ∀ x, (p : 𝓞 K) ^ M ∣ x - 1 → ‖A x‖ < ε) → ∃! a : (K →+* ℂ_[p]) → ℂ_[p], ∀ x, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → A x = ∑ τ, a τ * lg (τ x)
def LL : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (lg : ℂ_[p] → ℂ_[p]) (a : (K →+* ℂ_[p]) → ℂ_[p]) (τ₀ : K →+* ℂ_[p])
  (v₀ : Ideal (𝓞 K)), IsPadicLogOnNormOne lg → IsPlaceOfEmbedding₃ τ₀ v₀ → (∀ ε > 0, ∃ M : ℕ, ∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) →
    (∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → v = v₀ ∨ x - 1 ∈ v ^ M) → ‖∑ τ, a τ * lg (τ x)‖ < ε) → a τ₀ = 0
def TotallyComplexFieldPadicLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K]
  (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative ℂ_[p]), IsFiniteRankAdditiveMap ⊤ (fun g => (ψ g).toAdd) → ∃ d, Fd p ψ d ∧
    ((∀ x, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → om d (Ideal.span {x}) = 1) → ψ = 1) ∧ ∀ ε > 0, ∃ M : ℕ, ∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) →
      (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → MulAction.stabilizer (Ω ≃ₐ[K] Ω) w ≤ ψ.ker ∨ x - 1 ∈ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) ^ M) →
      ‖(om d (Ideal.span {x})).toAdd‖ < ε
end ProPGrothendieck.MeasureValuedCocycles
