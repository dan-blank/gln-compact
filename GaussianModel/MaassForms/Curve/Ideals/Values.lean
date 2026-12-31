import GaussianModel.MaassForms.Curve.Ideals.Lengths

noncomputable section

namespace Maass.Ideals

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Function

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ] {E E' : Divisor G P} {ε : ℝ}
  {X Y Y' : Ω.Sub ι}

def pairs (Y' X : Ω.Sub ι) : Ω.Sub (ι ⊕ ι) := (X.prod Y').comap (.pair .fst (.fst + .snd))

theorem mem_pairs {x} : x ∈ pairs Y' X ↔ (fun i => x (.inl i)) ∈ X ∧ (fun i => x (.inl i)) + (fun i => x (.inr i)) ∈ Y' := by
  simp [pairs, Pi.add_def]

variable [World Ω] {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P}

variable (W : v.IsFunctionFieldOf)

variable [IsRich Ω]

theorem distAt_val (X : Ω.Sub ι) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ y, v.Rational y → distAt (W.div (α.about y)) X (v.val y X) ≤ ε := by
  have q : 0 < ε / 4 := by positivity
  obtain ⟨B, b, near⟩ := v.exists_subbundle_dist_lt₃ (W.field X) q
  obtain ⟨w, near, w₀⟩ := (((tendsto_const_nhds.dist (v.tendsto_step b)).eventually_lt_const near).and (eventually_ge_atTop 0)).exists
  have z {w'} := v.h1_step (w := w) (w' := w') b.1
  replace b := W.bdl_iff.2 (v.subbundle_step b.1 w)
  generalize v.step B w = Y at near z b
  obtain ⟨T, m, e, o⟩ := exists_frame_off v (w + 1) Y
  filter_upwards [v.jets_Γ_val (W.field Y) q, thin_mass_pos, tendsto_mass_thin.eventually_le_const one_pos] with α h μ μ₁ y r
  have deg := (W.divisorDegree_div (r.div α)).trans (α.mass_about y)
  have V : PosDiv (W.div (α.about y)) := ⟨W.div_nonneg _, deg ▸ μ⟩
  have c := v.const_val r (W.field Y)
  have l := (len_sub_jets W m (r.div α) (by rw [α.mass_about]; linarith) b o c ((v.val y).on (W.field Y) o)).2
  rw [z (by rw [α.mass_about]; linarith), ← divisorDegree_mul_excess_red V.nonneg b (Neutral.bdl (W.neutral_iff.2 c)), deg] at l
  have : distAt (W.div (α.about y)) Y (v.val y Y) ≤ ε / 2 := by
    rw [distAt_eq V, dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq, (v.val y).rk_eq (W.field Y)]
    exact le_of_mul_le_mul_left (by linarith [h T m o y]) μ
  linarith [le_of_abs_le (abs_distAt_sub_le V X (v.val y X) Y (v.val y Y)), (v.val y).dist_le (W.field X) (W.field Y)]

theorem vol_tr (g : G) (E : ι → Divisor G P) (d : ∀ i, v.Div (E i)) (X : Ω.Sub ι) :
    vol (fun i => -W.div (E i)) (v.tr g X) = vol (fun i => -W.div (g • E i)) X := by
  have := Fintype.ofFinite ι
  have c : Continuous fun X : Ω.Sub ι => v.tr g X := (LipschitzWith.mk_one fun X Y => (v.val _).dist_le (W.field X) (W.field Y)).continuous
  refine eq_of_eq_on_bundle₂ (fun X b => ?_) ((continuous_vol _).comp c) (continuous_vol _) X
  refine eq_of_abs_sub_nonpos (le_of_h1 (W.bdl_iff.1 b) 1 fun w => ?_)
  obtain ⟨T, m, e, o⟩ := exists_frame_off v (w + (∑ i, E i).mass) X
  have l (k) : E k ≤ ∑ k, E k := Finset.single_le_sum (by simp) (by simp)
  have a := vol_sub_excess_mem_Icc W (v.translate_mem m g) (div_sum d _) l (W.bdl_iff.2 (v.subbundle_translate g (W.bdl_iff.1 b))) ((v.val _).on (W.field X) o)
  have a' := vol_sub_excess_mem_Icc W (E := fun i => g • E i) m ((div_sum d .univ).translate g) (fun i _ => l i _) b o
  have h (w) : v.h1 (v.tr g X) w = v.h1 X w := by
    simp only [Curve.Var.h1, v.h0_tr g (W.field X), v.ht_tr g (W.field X), (v.tr g).rk_eq (W.field X)]
  simp only [v.Γ_translate g m (dom W o), h, Frame.translate_K, Frame.translate_unit, Frame.translate_width, Divisor.mass_translate,
    sub_eq_of_eq_add e] at a a'
  rw [comp_apply, abs_le]; constructor <;> linarith [a.1, a.2, a'.1, a'.2, h1_nonneg W b T.width]

theorem lenAt_tr (g : G) (d : v.Div E) (f : Mat ι κ) (X : Ω.Sub ι) : lenAt (W.div E) f (v.tr g X) = lenAt (W.div (g • E)) f X := by
  rw [lenAt, lenAt, ← (v.tr g).map_map _ (W.field X), neg_inj]
  convert vol_tr W g (Sum.elim (fun _ : ι => 0) fun _ : κ => E) (by simp [d, v.div_zero]) _ using 3 with i i <;> cases i <;> simp

end Maass.Ideals
