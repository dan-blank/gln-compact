import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

universe u

namespace PadicSections
namespace V

open B

section Gen

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem uniformizer_valuation_pos_and_lt_one {V : HPlace k F} {t : F} (ht : IsUnif V t) :
    0 < V.1.valuation t ∧ V.1.valuation t < 1 :=
  ⟨zero_lt_iff.2 (Voc_unif_ne_zero V ht), ht.1⟩

theorem isDivOf_unique_of_uniformizers₂ (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F}
    {X Y : HDiv k F} (hX : IsDivOf k F f X) (hY : IsDivOf k F f Y) : X = Y := by
  ext V
  obtain ⟨t, ht⟩ := hunif V
  have h1 := (hX V t ht).symm.trans (hY V t ht)
  exact zpow_right_injective₀ (uniformizer_valuation_pos_and_lt_one ht).1 (uniformizer_valuation_pos_and_lt_one ht).2.ne h1

theorem add_nonneg_of_inL_of_isDivOf₂ (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F}
    {X Y : HDiv k F} (hX : InL X f) (hY : IsDivOf k F f Y) (V : HPlace k F) : 0 ≤ X V + Y V := by
  obtain ⟨t, ht⟩ := hunif V
  have h1 := hX V t ht
  rw [hY V t ht, zpow_le_zpow_iff_right_of_lt_one₀ (uniformizer_valuation_pos_and_lt_one ht).1 (uniformizer_valuation_pos_and_lt_one ht).2] at h1
  omega

theorem inL_of_forall_add_nonneg {f : F} {X Y : HDiv k F} (hY : IsDivOf k F f Y)
    (hXY : ∀ V, 0 ≤ X V + Y V) : InL X f := fun V t ht => by
  rw [hY V t ht, zpow_le_zpow_iff_right_of_lt_one₀ (uniformizer_valuation_pos_and_lt_one ht).1 (uniformizer_valuation_pos_and_lt_one ht).2]
  have := hXY V
  omega

theorem inL_one_of_effective {X : HDiv k F} (hX : ∀ V, 0 ≤ X V) : InL X (1 : F) :=
  inL_of_forall_add_nonneg (Y := 0) (fun V t _ => by simp) (fun V => by simpa using hX V)

theorem isDivOf_algebraMap_zero₁₀ {c : k} (hc : c ≠ 0) : IsDivOf k F (algebraMap k F c) 0 := fun V t _ => by
  rw [Finsupp.zero_apply, zpow_zero, CPDeg1_vconst V hc]

theorem divisor_eq_zero_of_finrank_lSp_eq_one (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {X Y : HDiv k F}
    (hl : Module.finrank k (LSp X) = 1) (hX : ∀ V, 0 ≤ X V) {f : F} (hf : f ∈ LSp X)
    (hf0 : f ≠ 0) (hY : IsDivOf k F f Y) : Y = 0 := by
  have h1 : (⟨1, Submodule.subset_span (inL_one_of_effective hX)⟩ : LSp X) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hl ⟨f, hf⟩
  have hc' : f = algebraMap k F c := by
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at this
    rw [← this, Algebra.smul_def, mul_one]
  have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc'; exact hf0 hc'
  rw [hc'] at hY
  exact (isDivOf_unique_of_uniformizers₂ hunif hY (isDivOf_algebraMap_zero₁₀ hc0))

end Gen


section Red

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem redDiv_single (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (V : HPlace E F)
    (hV : V.deg = 1) (n : ℤ) :
    G.redDiv2 h (Finsupp.single V n) = Finsupp.single (G.redPt2 h V hV) n := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply_single, dif_pos hV]
  rfl

end Red


end V
end PadicSections
