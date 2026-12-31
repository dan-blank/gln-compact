import GaussianModel.Foundations.Categories.FirstLimit.Distance

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
variable {C P ι : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] [Finite ι]
  {W : C} {I J : UnitSubobject C} {ε : ℝ}

section
variable {X B : SumSubobject W ι}

variable (b : IsBundle W) (r : rnk I = 1)
include b r

theorem degree_sup_le_of_sat (s : Sat X ⊤) (l : act I ⊤ ≤ B) (Y : SumSubobject W ι) : dgr (Y ⊔ B) ≤ dgr (X ⊔ B) - dgr I * (rnk (X ⊔ Y) - rnk X) := by
  have full {Y : SumSubobject W ι} (l' : B ≤ Y) (Y' : SumSubobject W ι) : rnk Y' ≤ rnk Y :=
    (subobjectRank_mono le_top).trans (by simpa only [subobjectRank_act b, r, one_mul] using subobjectRank_mono (l.trans l'))
  have sub : act I (X ⊔ Y) ≤ (X ⊔ Y) ⊓ (X ⊔ B) := le_inf (act_le ..) (((act_mono le_rfl le_top).trans l).trans le_sup_right)
  have e : X ⊓ act I (X ⊔ Y) = act I X := le_antisymm (((s.mono le_sup_left le_top).act b I).le_of_null inf_le_right
    (by rw [subobjectRank_act b, r, one_mul]; exact subobjectRank_mono (sup_le (act_le ..) inf_le_left))) (le_inf (act_le ..) (act_mono le_rfl le_sup_left))
  have h := size_modular degree X (act I (X ⊔ Y))
  rw [e, degree_act₂ b, degree_act₂ b, r] at h
  linarith [size_modular degree (X ⊔ Y) (X ⊔ B), dgr_le_of_le_of_rnk_le (show Y ⊔ B ≤ (X ⊔ Y) ⊔ (X ⊔ B) by order) (full le_sup_right _),
    dgr_le_of_le_of_rnk_le (sup_le (le_inf le_sup_left le_sup_left) sub)
      ((subobjectRank_mono inf_le_left).trans (by simpa only [subobjectRank_act b, r, one_mul] using subobjectRank_mono (le_sup_right (a := X) (b := act I (X ⊔ Y)))))]

end

variable (τ : Twists C P) {X Y : Subobject W}

end GaussianFoundations.Cat
