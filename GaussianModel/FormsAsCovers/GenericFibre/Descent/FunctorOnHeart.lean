import GaussianModel.FormsAsCovers.GenericFibre.Descent.SemistableFiltration
import GaussianModel.FormsAsCovers.GenericFibre.Descent.SuperadditiveLowerBound
import GaussianModel.FormsAsCovers.HallTheorem.Gluing.RankLift
import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.SubobjectBounds
import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.RankUpperBound
import GaussianModel.FormsAsCovers.ShearedStability.Slopes

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent FormsAsCovers.Shear.Good
open FormsAsCovers.Labels (Twists margin)
open FormsAsCovers.Shear (InHeart IsTest Steep Slopes)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {M : Type*} [Category M] [Abelian M] [Length M] {σ : Stability D} {J : Type} [Fintype J] {β l b : ℝ}
  {size : ℝ → ℕ} (W : Twists σ J β size) {K : D ⥤ M} [K.IsHomological] {δ t : D → ℝ} {A B X : D}

variable {W} (len_K : ∀ X, len (K.obj X) = ∑ a, σ.rk 0 ((W.T a).obj X))
include len_K

omit [K.IsHomological] in
theorem len_le_mass (X : D) : len (K.obj X) ≤ Fintype.card J / β * σ.mass X := by
  rw [len_K, div_mul_eq_mul_div, mul_div_assoc, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun a _ => (σ.rk_le_mass ..).trans ((le_div_iff₀' W.small.1).2 (W.mass_twist a X))

theorem exact_of_tri {f : A ⟶ X} {g : X ⟶ B} (t : IsTri f g) (a : σ.below (π / 2) A) :
    (((ShortComplex.mk f g t.zero).map K).Exact ∧ Epi (K.map g)) ∧ (W.Regular B → Mono (K.map f)) := by
  have ex {A X B} {f : A ⟶ X} {g : X ⟶ B} (t : IsTri f g) : ((ShortComplex.mk f g t.zero).map K).Exact := K.map_distinguished_exact _ t.choose_spec
  have zero {X} (n : ℤ) (h : ∀ a, σ.rk 0 (((W.T a).obj X)⟦n⟧) = 0) : IsZero (K.obj (X⟦n⟧)) :=
    isZero_of_len ((len_K _).trans (Finset.sum_eq_zero fun a _ => (σ.rk_iso (((W.T a).commShiftIso n).app X)).trans (h a)))
  exact ⟨⟨ex t, (ex t.rot.choose_spec).epi_f ((zero 1 fun j => σ.rk_of_below ((W.below_twist j a).shift (θ := -(π / 2)) 1)).eq_of_tgt ..)⟩,
    fun r => (ex t.inv.choose_spec).mono_g ((zero (-1) fun j => σ.rk_of_above ((r.twist j).1.shift (θ := π / 2) (-1))).eq_of_src ..)⟩

theorem shortExact_of_tri {f : A ⟶ X} {g : X ⟶ B} (t : IsTri f g) (a : σ.below (π / 2) A) (r : W.Regular B) :
    ((ShortComplex.mk f g t.zero).map K).ShortExact := have h := exact_of_tri len_K t a; .mk' h.1.1 (h.2 r) h.1.2

end FormsAsCovers.GenericFibreTheory
