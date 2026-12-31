import GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.SemistableExtensions

namespace SteinbergRankThree.Descent.Matrices.Slabs

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K F : Lin} [Tensor K] [Tensor F] {J ι : Type} [Finite ι] {S P : Set Site} {ε : ℝ}

structure Near (e : SitedFieldEmbedding K F) (P : Set Site) (A : J → F.Sub Unit) (M : F.Sub Unit) (Z : J → K.Sub Unit) (s η : ℝ) : Prop where
  pos : 0 < rk M
  off : On Pᶜ M
  nonneg : 0 ≤ s
  sparse (B) : rk (M ⊓ e B) ≤ s * rk B + η * rk M
  dense (x) : s * rk (Z x) ≤ (rk (A x) + η) * rk M
  existsCountableExceptional : ∃ H ⊆ Pᶜ, H.Countable ∧ ∀ ⦃ι : Type⦄ [Finite ι] (k : ι → J) ⦃Y⦄, On Hᶜ Y →
    rk M * (rk (pi (A ∘ k) ⊓ Y) - η * Nat.card ι) ≤ rk (e (pi (Z ∘ k)) ⊓ Y ⊓ M.pow _)
  back {B} : On Pᶜ B → ∃ C, On Pᶜ C ∧ rk M * (rk C - η) ≤ rk (M ⊓ B) ∧ ∀ x, rk (e (Z x) ⊓ M ⊓ B) ≤ rk M * (rk (A x ⊓ C) + η)

end SteinbergRankThree.Descent.Matrices.Slabs
