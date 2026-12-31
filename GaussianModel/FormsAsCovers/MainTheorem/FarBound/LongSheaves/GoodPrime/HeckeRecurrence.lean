import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.NearNullDecomposition
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.CuspFormRecurrence

noncomputable section
namespace FormsAsCovers.Summit.Far.Prime
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Cusp Fibres Filter NumberField
open FormsAsCovers.Tests.Hecke (Good)
open Grand (HasField Fld frank Exponent)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Summit.Hecke (dead IsProduct isTest_congr)
open scoped Matrix.Norms.Operator

open Polynomial in
theorem exists_tempered {k : ℕ} {α : Fin k → ℂ} (le : ∀ i, ‖α i‖ ≤ 1) : ∃ g, IsTempered g ∧ ∏ i, (X - C (α i)) ∣ g.map Complex.ofRealHom := by
  have eq (z : ℂ) : (X ^ 2 - C (2 * z.re) * X + C z.normSq).map Complex.ofRealHom = (X - C z) * (X - C (starRingEnd ℂ z)) := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Complex.ofRealHom_eq_coe]
    rw [← Complex.add_conj, ← Complex.mul_conj, C_add, C_mul]; ring
  refine ⟨∏ i, (X ^ 2 - C (2 * (α i).re) * X + C (α i).normSq), ?_⟩
  simp only [IsTempered, Polynomial.map_prod, eq, Finset.prod_mul_distrib]
  refine ⟨⟨Finset.univ.1.map α + Finset.univ.1.map (starRingEnd ℂ <| α ·), by simp [or_imp, forall_and, le], ?_⟩, dvd_mul_right ..⟩
  simp only [FormsAsCovers.Bound.withRoots, Multiset.map_add, Multiset.prod_add, Multiset.map_map]; rfl

variable {P : Type} [Divisors P] {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] {pr : P → Pair n} {Z : P → ℝ}

variable [IsGauss (Fld n)]

variable {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} {ρ : ℝ → ℝ} {g : Polynomial ℝ}

end FormsAsCovers.Summit.Far.Prime
