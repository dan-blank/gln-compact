import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

universe u

namespace PadicSections
namespace Y

open B

variable {K' FZ FY : Type u} [Field K'] [Field FZ] [Field FY] [Algebra K' FZ] [Algebra K' FY]
  [Algebra FZ FY]

theorem comap_ne_top_of_kummer (W : HPlace K' FY) {n : ℕ} (hn : 0 < n) {f : FZ} {y : FY}
    (hy : algebraMap FZ FY f = y ^ n) (hadj : IntermediateField.adjoin FZ ({y} : Set FY) = ⊤) :
    W.1.comap (algebraMap FZ FY) ≠ ⊤ := by
  intro htop
  have hall : ∀ a : FZ, algebraMap FZ FY a ∈ W.1 := fun a => by
    rw [← ValuationSubring.mem_comap, htop]; trivial
  have hyW : y ∈ W.1 := by
    by_contra hyn
    have h1 : 1 < W.1.valuation y := by
      rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hyn
    have h2 : W.1.valuation (y ^ n) ≤ 1 := by
      rw [← hy]; exact (ValuationSubring.valuation_le_one_iff _ _).mpr (hall f)
    rw [map_pow] at h2
    exact absurd h2 (not_le.mpr (one_lt_pow₀ h1 hn.ne'))
  have hint : IsIntegral FZ y :=
    ⟨Polynomial.X ^ n - Polynomial.C f, Polynomial.monic_X_pow_sub_C f hn.ne', by
      simp [Polynomial.eval₂_sub, hy]⟩
  have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
  apply W.2.2
  rw [eq_top_iff]
  intro z hz0
  clear hz0
  have hz : z ∈ (IntermediateField.adjoin FZ ({y} : Set FY)).toSubalgebra := by
    rw [hadj]; trivial
  rw [hsub] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hyW
  | algebraMap r => exact hall r
  | add x y _ _ hx hy => exact W.1.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact W.1.mul_mem _ _ hx hy

end Y
end PadicSections
