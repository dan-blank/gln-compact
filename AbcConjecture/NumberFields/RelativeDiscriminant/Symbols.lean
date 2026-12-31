import AbcConjecture.NumberFields.TorusDescent.Saturation
import AbcConjecture.NumberFields.RelativeDiscriminant.TorusInequality

noncomputable section
namespace AbcNumberFields.Relative
open Polynomial NumberField Module AbcNumberFields.TorusTowers AbcNumberFields.DegreeFree
open AbcVojtaHyperbolicity (ht normalizedLogRadical)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def charCoeff (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

variable {k} {d : ℕ}

def slope (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((ofCoeff (charCoeff k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (ofCoeff (charCoeff k d x₀))))

def IsArc (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ rootSymbols γ, PowerSeries.coeff 0 f = 0 → f = 0

end Defs

def ArcRoots : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L)) (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → IsArc (charCoeff k d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    ofCoeff (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (slope x₀ u)

def PlacesOver : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ), (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W = finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def ArcRootsOf : Prop := SymbolSizes → SymbolsSplit → ArcRoots
end AbcNumberFields.Relative
