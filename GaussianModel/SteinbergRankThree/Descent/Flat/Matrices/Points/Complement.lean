import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.NaturalTests
import GaussianModel.MaassForms.RichFields.Hall
import GaussianModel.MaassForms.RichFields.Cancellation
import GaussianModel.MaassForms.RichFields.CountableSaturation
import GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter Set

variable {L : Lin} {κ : Type} [Finite κ] {U P : Set Site} {X W : L.Sub κ}

theorem isCompl_iff_rk [Ranked L] : IsCompl X W ↔ rk W = Nat.card κ - rk X ∧ rk (X ⊓ W) = 0 := by
  rw [isCompl_iff, _root_.disjoint_iff, codisjoint_iff, ← rk_eq_zero, ← rk_eq_card]
  have := rk_sup_add_inf X W
  grind

@[simp] theorem isCompl_emb [Ranked L] {N : Lin} [Ranked N] (σ : Emb L N) : IsCompl (σ X) (σ W) ↔ IsCompl X W := by
  simp only [isCompl_iff_rk, ← Hom.map_inf, σ.rk_eq]

variable [Tensor L] (u : U.Countable) (p : P.Countable)
include u p

end SteinbergRankThree.Descent.Matrices
