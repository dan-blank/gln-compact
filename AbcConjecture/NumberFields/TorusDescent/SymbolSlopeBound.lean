module
public import AbcConjecture.NumberFields.TorusDescent.Saturation

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
open Polynomial NumberField AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def slope {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((ofCoeff (charCoeff d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (ofCoeff (charCoeff d x₀))))

def IsArc {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ rootSymbols γ, PowerSeries.coeff 0 f = 0 → f = 0

def ArcRoots : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  IsArc (charCoeff d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    ofCoeff (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (slope x₀ u)

def ArcRootsOf : Prop := SymbolSizes → SymbolsSplit → ArcRoots
end AbcNumberFields.TorusTowers
