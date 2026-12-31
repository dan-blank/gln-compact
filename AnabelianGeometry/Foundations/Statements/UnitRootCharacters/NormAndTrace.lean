import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.LocalIdeles

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {O : Type} [CommRing O] {k : Type} [Field k]
def VCb (p : ℕ) (V : (PowerSeries ka)ˣ →* Oˣ) : Prop := ∃ b : ℕ, ∀ (j : ℕ) (u : (PowerSeries ka)ˣ), PowerSeries.X ^ (b * p ^ j) ∣ (u : PowerSeries ka) - 1 → (p : O) ^ j ∣ (V u : O) - 1
def D1 (r₀ : O →+* k) (ψ : AddChar ka O) (V : (PowerSeries ka)ˣ →* Oˣ) (kk : ℕ) (γ : O) (hb : ℕ → PowerSeries ka → k) : Prop :=
  ∀ (W : Submodule ka (PowerSeries ka)) [Fintype W] (r r' : (PowerSeries ka)ˣ) (μ : Module.Dual ka W) (u : W → (PowerSeries ka)ˣ), (∀ w ∈ W, PowerSeries.X ^ kk ∣ w) →
    PowerSeries.X ^ kk ∣ (r' : PowerSeries ka) - (r : PowerSeries ka) → (∀ w, (u w : PowerSeries ka) = r' + w) → ∃ y : O,
      ∑ w : W, (V (u w / r) : O) * ψ (μ w) = (Fintype.card W : O) * ((if μ = 0 then 1 else 0) + γ * y) ∧ r₀ y = if μ = 0 then 0 else
        hb (Module.finrank ka W) ((∏ w : W with μ w = 1, (w : PowerSeries ka)) * ((r⁻¹ : (PowerSeries ka)ˣ) : PowerSeries ka) ^ Nat.card ka ^ (Module.finrank ka W - 1))
def hS [Algebra ka k] (a : PowerSeries ka) : HahnSeries ℚ k := HahnSeries.ofPowerSeries ℚ k (a.map (algebraMap ka k))
def D2 [Algebra ka k] (p kk io : ℕ) (hb : ℕ → PowerSeries ka → k) (Ψ : HahnSeries ℚ k →ₗ[k] k) : Prop := ∀ M ≥ 1, ∀ (a : PowerSeries ka) (x : HahnSeries ℚ k),
  x ^ Nat.card ka ^ (M - 1) = hS a → -∑ᶠ c : kaˣ, (algebraMap ka k (c : ka) ^ p ^ io)⁻¹ * hb M ((c : ka) • (PowerSeries.X ^ (kk * Nat.card ka ^ (M - 1)) * a)) = Ψ x ^ p ^ io
def IsNormTraceLift {ka' : Type} [Field ka'] [Algebra ka ka'] (V : (PowerSeries ka)ˣ →* Oˣ) (V' : (PowerSeries ka')ˣ →* Oˣ) : Prop := ∀ (u : (PowerSeries ka')ˣ) (w : (PowerSeries ka)ˣ),
  (w : PowerSeries ka).map (algebraMap ka ka') = ∏ᶠ σ : ka' ≃ₐ[ka] ka', (u : PowerSeries ka').map (σ : ka' →+* ka') → V' u = V w
end
def ForAllPowerSeriesUnitCharacters (P : ∀ (_ : ℕ) (O : Type) [CommRing O] (_ : O) (ka k : Type) [Field ka] [Field k] (_ : O →+* k) (_ : (PowerSeries ka)ˣ →* Oˣ), Prop) : Prop := EulerProductAndPowerSums.ForallFiniteResidueDomain fun p O _ π =>
  ∀ (ka k : Type) [Field ka] [Finite ka] [CharP ka p] [Field k] [IsAlgClosed k] [CharP k p] (r₀ : O →+* k) V, r₀ π = 0 → VCb p V → P p O π ka k r₀ V
def D3 : Prop := ForAllPowerSeriesUnitCharacters fun _ O _ _ ka _ _ _ r₀ V => ∀ γ : O, γ ≠ 0 → ∃ k' ≥ 1, ∀ (ka' : Type) [Field ka'] [Finite ka'] [Algebra ka ka'] V' (ψ : AddChar ka' O), IsNormTraceLift V V' → ψ ≠ 1 →
  D1 r₀ ψ V' k' γ fun _ _ => 0
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
