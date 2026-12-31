import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Chain

noncomputable section
namespace SteinbergRankThree.Descent.Graded
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Pieces Finset

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {A B C A' B' Z : (Fun k).Sub Unit} {μ ν : ℝ} {R : Set Site}

variable (S) in
structure Layer (A B : (Fun k).Sub Unit) (μ : ℝ) : Prop where
  lower : S.V.Subsheaf A
  upper : S.V.Subsheaf B
  le : A ≤ B
  bound : S.SlopeBound (1, 0) A B μ

theorem _root_.SteinbergRankThree.Descent.Pieces.Gentle.layer (h : Gentle S A μ) : Layer S A ⊤ μ := ⟨h.1, Class.top _, le_top, h.2⟩

namespace Layer

theorem refl (a : S.V.Subsheaf A) : Layer S A A μ := ⟨a, a, le_rfl, fun _ _ l u => by simp [u.antisymm l]⟩

variable (h : Layer S A B μ)
include h

theorem mono (l : μ ≤ ν) : Layer S A B ν :=
  { h with bound := fun _ y a t => (h.bound y a t).trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_mono a))) }

theorem inf (c : S.V.Subsheaf C) : Layer S (A ⊓ C) (B ⊓ C) μ := ⟨Class.inf _ h.1 c, Class.inf _ h.2 c, inf_le_inf_right _ h.le, fun Y y a b => by
  rw [show A ⊓ C = A ⊓ Y by order]
  linear_combination h.bound (Class.sup _ h.1 y) le_sup_left (sup_le h.le (b.trans inf_le_left)) + height_submodular h.1 y + μ * rk_sup_add_inf A Y⟩

theorem two (h' : Layer S B C ν) (z : S.V.Subsheaf Z) (a : A ≤ Z) (c : Z ≤ C) : height S A - height S Z ≤ μ * (rk Z - rk A) + (ν - μ) * exc Z B := by
  rw [exc]
  linear_combination h.bound (Class.inf _ z h.2) (le_inf a h.le) inf_le_right + h'.bound (Class.sup _ z h.2) le_sup_right (sup_le c h'.le) +
    height_submodular z h.2 + μ * rk_sup_add_inf Z B

theorem trans (h' : Layer S B C μ) : Layer S A C μ := ⟨h.1, h'.2, h.le.trans h'.le, fun _ z a c => by linarith [h.two h' z a c]⟩

theorem mul (h' : Layer S A' B' ν) (a : On R A) (b : On R B) (a' : On Rᶜ A') (b' : On Rᶜ B') : Layer S (A ⊔ A') ((A ⊔ B') ⊓ (B ⊔ A')) (μ + ν) := by
  rw [sup_inf_assoc_of_le _ (le_sup_of_le_left h.le), ← inf_sup_assoc_of_le _ h'.le, inf_comm, sup_comm (B ⊓ B'), ← sup_assoc]
  have s := Class.sup _ h.1 h'.1
  exact ⟨s, Class.sup _ s (Class.inf _ h.2 h'.2), le_sup_left, h.bound.mul h'.bound h.1 h.2 h'.1 h'.2 h.le h'.le ⟨a, b⟩ ⟨a', b'⟩⟩

end Layer

theorem Layer.map {K F : RankTwoForms.Ground} {A B} (h : Layer K.S A B μ) (e : K.Hom F) : Layer F.S (Fun.map e.emb A) (Fun.map e.emb B) μ :=
  ⟨subsheaf_map e h.1, subsheaf_map e h.2, (Fun.map e.emb).mono h.le, safe_one e h.1 h.2 h.le h.bound⟩

end SteinbergRankThree.Descent.Graded
