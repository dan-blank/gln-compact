import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.FibrePolynomial
import GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.LineBundleAction
import GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {w₀ w w' : ℝ}

theorem finite_shifts {C : Set AffineTransversal} (c : IsCompact C) (R) :
    {a : D | (∃ x ∈ C, Aff.ofShift a • x ∈ C) ∧ ∃ y ∈ region AffineLeaf R, Aff.ofShift a • y ∈ region AffineLeaf R}.Finite := by
  refine (finite_addr ((c.prod c).image (f := fun p : AffineTransversal × AffineTransversal => (p.1.2 - p.2.2) * (p.2.1.1⁻¹).1) (by fun_prop))
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : Row) (ℓ ^ R * ℓ ^ R))).subset fun a ⟨⟨x, p, q⟩, y, u, v⟩ =>
      ⟨⟨(_, x), ⟨q, p⟩, by simp [ofShift_smul_affineTransversal]⟩, fun j _ => mem_closedBall_zero_iff.2 (?_ : ‖matL a j‖₊ ≤ ℓ ^ R * ℓ ^ R)⟩
  simp only [ofShift_smul, mem_region_aff, pi_nnnorm_le_iff] at u v
  grw [y.1.le_height_mul_form, mem_region_iff_height.1 u.1]
  gcongr; simpa [Aff.site_vec] using nnnorm_sub_le_of_le (v.2 j) (u.2 j)

instance : IsFoliation AffineLeaf Aff AffineTransversal where
  transversal := inferInstance
  leafAction := inferInstance
  openPos := inferInstance
  free {a x} e := Aff.ext (IsFoliation.free (P := Hs) (congrArg Prod.fst e)) (addr.injective (by simpa [Aff.smul_affineTransversal, -map_eq_zero] using congrArg Prod.snd e))
  proper {C} R c := by
    refine Set.Finite.of_finite_fibers Aff.lin ((IsFoliation.proper (P := Hs) (Γ := Γ) R (c.image continuous_fst)).subset ?_) fun γ _ => ?_
    · rintro _ ⟨a, ⟨⟨x, p, q⟩, y, u, v⟩, rfl⟩
      exact ⟨⟨_, ⟨x, p, rfl⟩, _, q, rfl⟩, y.1, (mem_region_aff.1 u).1, (mem_region_aff.1 v).1⟩
    obtain ⟨R', h⟩ := exists_region_smul AffineLeaf (Aff.ofLin γ)⁻¹ R
    refine ((finite_shifts (c.union (c.smul (Aff.ofLin γ)⁻¹)) (R ⊔ R')).image (Aff.mk γ)).subset ?_
    rintro a ⟨⟨⟨x, p, q⟩, y, u, v⟩, rfl⟩
    refine ⟨a.shift, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, eq_inv_mul_of_mul_eq a.ofLin_mul_ofShift, mul_smul]
    exact ⟨⟨x, .inl p, .inr ⟨_, q, rfl⟩⟩, y, region_mono le_sup_left u, region_mono le_sup_right (h _ v)⟩

theorem hasBoundedDistortion_height (z : Hs) : HasBoundedDistortion z.vec (height z) := fun x => ⟨z.form_le_height x, z.le_height_mul_form x⟩

@[simp] theorem growth_slide (a y) : growth (slide a y) = growth y := by
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← Metric.infDist_image (isometry_add_left (y.1.form (a j))) (x := y.2 j), ← Set.range_comp]
  exact congrArg _ ((add_left_surjective (a j)).range_comp y.1.form ▸ by simp [Function.comp_def])

@[simp] theorem growth_smul (a : Aff) (y) : growth (a • y) = growth y := by
  rw [← a.ofLin_mul_ofShift, mul_smul, ofShift_smul, ← growth_slide (matL a.shift) y, ofLin_smul, Γ.smul_Hs, Hs.sl_smul,
    show unitMat a.lin.1 = (Γ.toSL a.lin).toGL from Units.ext rfl]
  generalize slide _ y = y, Γ.toSL a.lin = γ
  have n := inv_ne_zero (y.1.factor_ne_zero γ.toGL)
  have e : (γ.toGL • y.1).vec = (y.1.factor γ.toGL)⁻¹ • site y.1.vec γ.1 := funext (Hs.vec_smul _ _)
  have r : Set.range (γ.toGL • y.1).form = (y.1.factor γ.toGL)⁻¹ • Set.range y.1.form := by
    rw [← (Matrix.vecMul_surjective_iff_isUnit.2 γ.toGL.isUnit).range_comp y.1.form, Set.smul_set_range]; exact congrArg _ (funext (Hs.form_smul _ _))
  simp only [growth, e, r, Pi.smul_apply, infDist_smul₀ n, potential_smul _ n, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 n)]
  simp [(hasBoundedDistortion_height y.1).potential_site]

@[simp] theorem weight_slide (i : σ) (x a y) : weight w₀ w i x (slide a y) = weight w₀ w i x y := by simp [weight]

@[simp] theorem bundle_ofShift (a : D) (i : σ) (y) : bundle w₀ (.ofShift a) i y = 1 := (canonical w₀).one i _

variable {L : Lam.Label K AffineLeaf Aff AffineTransversal} {s : L.Fun}

end SteinbergRankThree.Coordinates.Theta
