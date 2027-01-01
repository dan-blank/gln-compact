import GaussianModel.MaassForms.Curve.Defs
import GaussianModel.MaassForms.RichFields.CompleteLattice
import GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace Maass.Line
open GaussianFoundations Finset Filter

variable {k : Lin} [Tensor k] {R : Set Site} {X X' Y Y' S : k.Sub Unit} {I : Type*} {s : Finset I}

theorem excess_product₂ (x : On R X) (x' : On R X') (y : On Rᶜ Y) (y' : On Rᶜ Y') : exc (X ⊓ Y) (X' ⊔ Y') = exc X X' * exc Y Y' := by
  have a := isProduct_inf.excess_layer₂ (a := X) (a' := X') (b := Y ⊔ Y') (b' := Y') (by indep) (by indep) (by indep) (by indep) le_sup_right
  simp only [top_inf_eq] at a
  rw [show exc Y Y' = rk (Y ⊔ Y') - rk Y' from rfl, ← a]
  have b : Y' ⊔ X ⊓ (Y ⊔ Y') = Y' ⊔ X ⊓ Y := by
    rw [Indep.inf_sup (by indep) (by indep), sup_comm (X ⊓ Y), ← sup_assoc, sup_of_le_left (inf_le_right : X ⊓ Y' ≤ Y')]
  have c : exc (Y' ⊔ X ⊓ Y) (Y' ⊔ X' ⊓ (Y ⊔ Y')) = exc (X ⊓ Y) (Y' ⊔ X' ⊓ (Y ⊔ Y')) := by
    simp only [exc]; rw [← sup_sup_distrib_left, sup_left_comm]
  rw [b, c, ← sup_inf_assoc_of_le _ le_sup_right, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc (X ⊓ Y), sup_comm Y' X',
    inf_of_le_left (b := Y ⊔ Y') (inf_le_left.trans (inf_le_right.trans le_sup_left))]

theorem inf_sup_indep (h : Indep X Y) (h' : Indep X' Y) : X ⊓ X' ⊔ Y = (X ⊔ Y) ⊓ (X' ⊔ Y) := by
  simpa [sup_comm Y] using isProduct_inf.layer_inf (a := X) (a' := X') (b := ⊤) (b' := Y) (by simp) h (by simp) h' le_top

variable {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P] (T : Frame k G P) {E : I → Divisor G P} {A : I → k.Sub Unit}

theorem K_anti {E E' : Divisor G P} (h : E ≤ E') : T.K E' ≤ T.K E := by rw [← sup_of_le_right h, T.K_sup]; exact inf_le_left

theorem K_le (E : Divisor G P) : T.K E ≤ T.K 0 := K_anti T bot_le

theorem excess_kernel_le_mass₂ (E : Divisor G P) : exc (T.K 0) (T.K E) ≤ T.unit * E.mass := by
  rw [excess_of_ge₂ (K_le T E), T.rk_K, T.rk_K, ← mul_sub, Divisor.mass_zero]
  have := T.unit_pos; have := E.mass_nonneg; gcongr; grind

theorem excess_mark_le₂ (E : Divisor G P) (l : S ≤ T.K 0) (y : On T.sitesᶜ Y) (y' : On T.sitesᶜ Y') :
    exc S (T.K E ⊔ Y') ≤ exc S (T.K E ⊔ Y) + T.unit * E.mass * exc Y Y' := by
  have a := excess_triangle₄ S (T.K E ⊔ T.K 0 ⊓ Y) (T.K E ⊔ Y')
  have b : exc S (T.K E ⊔ T.K 0 ⊓ Y) = exc S (T.K E ⊔ Y) := by
    rw [inf_comm, ← sup_inf_assoc_of_le _ (K_le T E), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_of_le_left (inf_le_left.trans l)]
  have c := excess_sup_le₂ (T.K E) (T.K 0 ⊓ Y) (T.K E ⊔ Y')
  rw [excess_eq_zero₂.2 (le_sup_left : T.K E ≤ _), excess_product₂ (T.on_K _) (T.on_K _) y y'] at c
  linarith [mul_le_mul_of_nonneg_right (excess_kernel_le_mass₂ T E) (exc_nonneg Y Y')]

end Maass.Line
