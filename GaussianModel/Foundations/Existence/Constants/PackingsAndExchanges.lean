import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Image
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Factor
import GaussianModel.Foundations.Galois.ConstantFieldAxioms

noncomputable section
namespace GaussianFoundations.Existence
open Galois Lin.Sub Matrix
variable {N : Type} [Hermitian N] [Constants N] {ι κ : Type} [Fintype ι] [Fintype κ] {u : N}

theorem isPacking_image {w : ι → N} {Q : Sp N} (l : ∀ i, im (w i) ≤ Q) (r : Fintype.card ι * rk Q = 1) (t : Finset.univ.sup (fun i => im (star (w i))) = ⊤)
    (n : rank u = 1) : IsPacking (image (.of fun i (_ : Unit) => Sum.elim w (fun _ : Unit => u) i)) := by
  set f : Matrix (ι ⊕ Unit) Unit N := .of fun i _ => Sum.elim w (fun _ : Unit => u) i
  have a : rk ((image f).map .fst) = 1 := by rw [map_image, rk_image, ← mrank_star, ← rk_image, image_row, Mat.pull_over_mul]; simp [f, t]
  have b : (image f).map .snd = ⊤ := by simp [map_image, image_unit, f, im_eq_top, n]
  have c : rk (image f) ≤ 1 := by rw [rk_image, ← mrank_star, ← rk_image]; exact rk_le_one _
  refine ⟨⟨Q, eq_of_le_of_rk_le (fun x m => mem_pow.2 fun i => ?_) (by simp [a, r])⟩, b, rk_eq_zero.1 (le_antisymm ?_ (rk_nonneg _)),
    rk_eq_zero.1 (le_antisymm ?_ (rk_nonneg _))⟩
  · have : (image f).map .fst ≤ Q.comap (.pull fun _ => i) := by simp [map_image, image_le_comap, image_unit, f, l]
    simpa using this m
  · linarith [rk_exact .fst (image f)]
  · have := rk_exact .snd (image f); rw [b, rk_top, Nat.card_unique, Nat.cast_one] at this; linarith

def graphOf (u : N) : (k N).Sub (Unit ⊕ Unit) := image (.of fun i (_ : Unit) => Sum.elim (fun _ => 1) (fun _ => u) i)

theorem isPacking_graphOf (n : rank u = 1) : IsPacking (graphOf u) := isPacking_image (Q := ⊤) (by simp) (by simp) (by simp) n
theorem on_graphOf {S} (m : u ∈ alg S) : On S (graphOf u) := on_image (by simp [m])

end GaussianFoundations.Existence
