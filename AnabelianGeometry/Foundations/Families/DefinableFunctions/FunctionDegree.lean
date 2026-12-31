import Mathlib
import AnabelianGeometry.Foundations.Curves.FunctionDegree.Main
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace FunctionDegreePoleDivisor

open B UltralimitFunctionField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem deg_sum (hdeg : ∀ V : HPlace K F, V.deg = 1) {d : ℕ} (P : Fin d → HPlace K F) :
    HDiv.deg (∑ j, Finsupp.single (P j) (1 : ℤ) : HDiv K F) = d := by
  calc HDiv.deg (∑ j, Finsupp.single (P j) (1 : ℤ) : HDiv K F)
      = ∑ j : Fin d, HDiv.deg (Finsupp.single (P j) (1 : ℤ) : HDiv K F) := map_sum (degHom K F) _ _
    _ = ∑ _j : Fin d, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [divisor_deg_single₇, hdeg]; simp
    _ = d := by simp

theorem sum_nonneg {d : ℕ} (P : Fin d → HPlace K F) (V : HPlace K F) :
    0 ≤ (∑ j, Finsupp.single (P j) (1 : ℤ) : HDiv K F) V := by
  classical
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem decomp (D : HDiv K F) (hD : ∀ V, 0 ≤ D V) :
    ∃ l : List (HPlace K F), (l.map fun V => (Finsupp.single V (1 : ℤ) : HDiv K F)).sum = D := by
  classical
  obtain ⟨D', rfl⟩ : ∃ D' : HPlace K F →₀ ℕ,
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) D' = D := by
    refine ⟨D.mapRange Int.toNat (by simp), ?_⟩
    ext V
    simp [Int.toNat_of_nonneg (hD V)]
  clear hD
  refine Finsupp.induction D' ⟨[], by simp⟩ ?_
  rintro a b f - - ⟨l, hl⟩
  refine ⟨List.replicate b a ++ l, ?_⟩
  rw [List.map_append, List.sum_append, hl, map_add, List.map_replicate, List.sum_replicate]
  congr 1
  simp [Finsupp.smul_single]

end FunctionDegreePoleDivisor
end G
end PadicSections
