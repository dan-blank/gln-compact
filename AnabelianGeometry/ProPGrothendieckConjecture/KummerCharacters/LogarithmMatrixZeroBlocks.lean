import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
def LogarithmMatrixZeroBlockBound (p : ℕ) [Fact p.Prime] : Prop := ∀ (lg : ℂ_[p] → ℂ_[p]) (d l u w : ℕ) (A : Matrix (Fin d) (Fin l) ℂ_[p]), IsPadicLogOnNormOne lg →
  (∀ i j, ‖A i j‖ = 1 ∧ IsAlgebraic ℚ (A i j)) → ∃ (a b : ℕ) (S : Matrix (Fin a) (Fin d) ℤ) (H : Matrix (Fin l) (Fin b) ℤ),
    LinearIndependent ℤ S.row ∧ LinearIndependent ℤ H.col ∧ S.map ((↑) : ℤ → ℂ_[p]) * A.map lg * H.map ((↑) : ℤ → ℂ_[p]) = 0 ∧
      u * (d - a) + w * (l - b) ≤ (u + w) * (A.map lg).rank
section
variable (K : Type) [CommRing K] {I : Type}
variable {K}
variable (K)
def xy (m : ℕ) : List (Fin 2) := List.replicate (m - 1) 0 ++ [1]
end
section
variable {p : ℕ} [Fact p.Prime] {P Γ I : Type} [Group P] [TopologicalSpace P] [Group Γ] [TopologicalSpace Γ]
def IsWeightedWordExpansion (wt : I → ℕ) (la : Γ →* ℤ_[p]ˣ) (μ : List I → Γ → ℚ_[p]) : Prop := (∀ w, Continuous (μ w)) ∧ (∀ g, μ [] g = 1) ∧
  (∀ w g h, μ w (g * h) = ∑ i ∈ Finset.range (w.length + 1), μ (w.take i) g * (((la g : ℤ_[p]) : ℚ_[p]) ^ ((w.drop i).map wt).sum * μ (w.drop i) h)) ∧
  ∀ (a b : ℕ) (u : Fin (a + b) → I) g, μ (List.ofFn fun i => u (Fin.castAdd b i)) g * μ (List.ofFn fun i => u (Fin.natAdd a i)) g =
    ∑ π : Equiv.Perm (Fin (a + b)) with (∀ i i' : Fin (a + b), i < i' → (i'.1 < a ∨ a ≤ i.1) → π i < π i'), μ (List.ofFn (u ∘ π.symm)) g
def IsExponentialMagnusExpansion [DecidableEq I] (x : I → P) (μ : List I → P → ℚ_[p]) : Prop := IsWeightedWordExpansion (fun _ => 0) 1 μ ∧
  (∀ i w, μ w (x i) = if w = List.replicate w.length i then (w.length.factorial : ℚ_[p])⁻¹ else 0) ∧ ∀ g, (∀ w, w ≠ [] → μ w g = 0) → g = 1
variable (A : FreePair₂ p P) (μ : List (Fin 2) → P → ℚ_[p])
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
def OddWeightCharactersNonzero (κ : ℕ → (Ω ≃ₐ[ℚ] Ω) → ℚ_[p]) : Prop := (∃ i₀, ∀ i ≥ i₀, ∃ g, cy p ℚ Ω g = 1 ∧ κ i g ≠ 0) ∧ ∀ i i', p - 1 ∣ 2 * i + 2 → p - 1 ∣ 2 * i' + 2 →
  (∃ g, cy p ℚ Ω g = 1 ∧ κ i g ≠ 0) ∧ ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∀ g, cy p ℚ Ω g = 1 →
    ∃ d, d • w = w ∧ cy p ℚ Ω d = 1 ∧ κ i d = κ i g ∧ κ i' d = κ i' g
end
end ProPGrothendieck.KummerCharacters₂
