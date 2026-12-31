import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement
import AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_eq_of_isUnif₁₈ {V : B.HPlace ka K} {t t' : K} (ht : B.IsUnif V t) (ht' : B.IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem valuation_pos_of_isUnif₇ {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)

theorem valuation_zpow_anti_of_isUnif {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) {m n : ℤ} (h : m ≤ n) :
    V.1.valuation t ^ n ≤ V.1.valuation t ^ m :=
  zpow_le_zpow_right_of_le_one₀ (valuation_pos_of_isUnif₇ ht) ht.1.le h

theorem valuation_zpow_strictAnti_of_isUnif {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) {m n : ℤ} (h : m < n) :
    V.1.valuation t ^ n < V.1.valuation t ^ m :=
  zpow_lt_zpow_right_of_lt_one₀ (valuation_pos_of_isUnif₇ ht) ht.1 h

theorem divisor_deg_add₇ (D E : B.HDiv ka K) : (D + E).deg = D.deg + E.deg :=
  (B.degHom ka K).map_add D E

theorem divisor_deg_sub₇ (D E : B.HDiv ka K) : (D - E).deg = D.deg - E.deg :=
  (B.degHom ka K).map_sub D E

theorem divisor_deg_zsmul₄ (n : ℤ) (D : B.HDiv ka K) : (n • D).deg = n * D.deg := by
  change (B.degHom ka K) (n • D) = n * (B.degHom ka K) D
  rw [map_zsmul, smul_eq_mul]

theorem divisor_deg_single₆ (P : B.HPlace ka K) (n : ℤ) :
    B.HDiv.deg (Finsupp.single P n : B.HDiv ka K) = n * P.deg := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem deg_finsetDivisor (T : Finset (B.HPlace ka K)) : (fD T).deg = ∑ P ∈ T, (P.deg : ℤ) := by
  unfold fD
  have := map_sum (B.degHom ka K) (fun v => Finsupp.single v (1 : ℤ)) T
  change (B.degHom ka K) _ = _
  rw [this]
  refine Finset.sum_congr rfl fun P _ => ?_
  change B.HDiv.deg (Finsupp.single P (1 : ℤ) : B.HDiv ka K) = _
  rw [divisor_deg_single₆, one_mul]

theorem finsetDivisor_apply (T : Finset (B.HPlace ka K)) (V : B.HPlace ka K) :
    fD T V = if V ∈ T then 1 else 0 := by
  unfold fD
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end FunctionFieldLFunctionRoots
end G
end PadicSections
