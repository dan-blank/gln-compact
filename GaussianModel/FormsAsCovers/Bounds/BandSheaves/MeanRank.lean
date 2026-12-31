import GaussianModel.FormsAsCovers.HallTheorem.Gluing.RankLift
import GaussianModel.Ramanujan.Descent.Cone

noncomputable section
namespace FormsAsCovers.Bound.Layers
open CategoryTheory Limits Real RamanujanBound MeasureTheory Hall
open RamanujanBound.Descent (cone toCone tri_cone)

theorem rank_comp_le_of_exact {C : Type*} [Category C] [Abelian C] [SemiLength C] {S : ShortComplex C} (h : S.Exact) {W Y : C}
    (u : W ⟶ S.X₂) (v : S.X₂ ⟶ Y) : rank (u ≫ v) ≤ rank (u ≫ S.g) + rank (S.f ≫ v) := by
  have a := (Glue.within_of_exact h (𝟙 _)).rank_le v
  have b := rank_comp_le_right (kernel.lift S.g (kernel.ι (u ≫ S.g) ≫ u) (by simp)) (kernel.ι S.g ≫ v)
  have c := rank_sylvester (kernel.ι (u ≫ S.g)) (u ≫ v)
  have d := len_kernel (u ≫ S.g)
  simp only [Category.comp_id, kernel.lift_ι_assoc, Category.assoc] at a b
  rw [rank_of_mono (kernel.ι _)] at c
  linarith

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (σ : Stability D) {A B C W Y : D}

variable [IsTriangulated D]

def rankAt (a : ℝ) (f : A ⟶ B) : ℝ := rank ((cohomology σ.toSlicing a).map f)

theorem rankAt_comp_le (a : ℝ) (f : A ⟶ B) (g : B ⟶ C) : rankAt σ a (f ≫ g) ≤ σ.rk (a + π / 2) B := by
  rw [rankAt, Functor.map_comp, ← len_cohomology]
  exact rank_comp_le_mid ..

end FormsAsCovers.Bound.Layers
