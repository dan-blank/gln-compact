import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
section
open Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open BadulescuRenardClassification Loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
section
variable {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i) {p : GL (Fin n) 𝕜}
theorem det_P (h : ∀ a b, β.blk b < β.blk a → p.val a b = 0) :
    p.val.det = ∏ i, (Matrix.of fun a b => p.val (o i a).1 (o i b).1).det := by
  rw [BlockTriangular.det_fintype (b := β.blk) fun a b e => h a b e]
  exact Finset.prod_congr rfl fun i _ => (det_submatrix_equiv_self (o i).toEquiv _).symm
theorem ex_P' (h : ∀ a b, β.blk b < β.blk a → p.val a b = 0) : ∃ l : LeviProductGL 𝕜 m, InP β o l p :=
  ⟨fun i => GeneralLinearGroup.mkOfDetNeZero _
    (Finset.prod_ne_zero_iff.1 (det_P o h ▸ p.det_ne_zero) i (Finset.mem_univ i)), h, fun _ _ _ => rfl⟩
variable {o}
end
theorem span_ex {X Y : Type} {A : Set (X → ℂ)} {S : Submodule ℂ (Y → ℂ)} (R : X → Y → Prop) (c : Y → ℂ)
    (h : ∀ f ∈ A, ∃ F ∈ S, ∀ x y, R x y → f x = c y * F y) :
    ∀ f ∈ Submodule.span ℂ A, ∃ F ∈ S, ∀ x y, R x y → f x = c y * F y := fun f hf => by
  induction hf using Submodule.span_induction with
  | mem _ a => exact h _ a
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨F, a, e⟩ := a
    obtain ⟨G, b, e'⟩ := b
    exact ⟨_, add_mem a b, fun x y r => by simp [e x y r, e' x y r, mul_add]⟩
  | smul t _ _ a =>
    obtain ⟨F, a, e⟩ := a
    exact ⟨_, S.smul_mem t a, fun x y r => by simp [e x y r, mul_left_comm]⟩
theorem ind_ev {β : SymplecticTransfer.Blocks n} {d : Fin β.r → Md 𝕜} {o} : ∀ f ∈ ind β d o, ∃ F ∈ leviTensor d,
    ∀ p l, InP β o l p → f p = dl β l * F l :=
  span_ex _ _ fun f h => let ⟨F, a, e⟩ := h.2.2 1 (one_mem _); ⟨F, a, fun p l q => (congrArg f (mul_one p)).symm.trans (e l p q)⟩
def d2 (x y : Md 𝕜) : Fin 2 → Md 𝕜
  | 0 => x
  | 1 => y
end AutomorphicRepresentationsGL.ShintaniLocalBaseChange
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open BadulescuRenardClassification Loc
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
section
variable {β : SymplecticTransfer.Blocks n} {d : Fin β.r → Md 𝕜} {o : ∀ i, Fin (d i).1 ≃o β.B i} {f : GL (Fin n) 𝕜 → ℂ}
theorem InducedSpace.rt (h : IsInducedSection₂ d o f) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : rt k f ∈ ind β d o := Submodule.subset_span ⟨smoothG_rightTranslate h.1 k, by
  have := h.2.1
  unfold IsRightTranslationFinite at this
  exact BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem _ fun k' hk' => Loc.rightTranslate_mul_eq k' k f ▸ rightTranslate_mem_span_translates f (mul_mem hk' hk), fun k' hk' =>
    let ⟨F, a, e⟩ := h.2.2 _ (mul_mem hk' hk); ⟨F, a, fun l p q => (congrArg f (mul_assoc _ _ _)).trans (e l p q)⟩⟩
theorem slices (i) (U : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) [FiniteDimensional ℂ U] (hU : U ≤ ind β d o) :
    ∃ W ≤ (d i).2, FiniteDimensional ℂ W ∧ ∀ u ∈ U, ∀ l : LeviProductGL 𝕜 fun i => (d i).1,
      (fun y => (dl β (Function.update l i y))⁻¹ * u (lev o (Function.update l i y))) ∈ W := by
  classical
  have A : ∀ F ∈ leviTensor d, ∃ W ≤ (d i).2, FiniteDimensional ℂ W ∧ ∀ l, (fun y => F (Function.update l i y)) ∈ W := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨φ, h, rfl⟩ := h
      refine ⟨ℂ ∙ φ i, (Submodule.span_singleton_le_iff_mem _ _).2 (h i), inferInstance, fun l =>
        Submodule.mem_span_singleton.2 ⟨∏ j ∈ Finset.univ.erase i, φ j (l j), funext fun y => ?_⟩⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm (φ i y)]
      exact congrArg (· * _) (Finset.prod_congr rfl fun j e => by rw [Function.update_of_ne (Finset.ne_of_mem_erase e)])
    | zero => exact ⟨⊥, bot_le, inferInstance, fun _ => rfl⟩
    | add _ _ _ _ a b =>
      obtain ⟨W, a, _, e⟩ := a
      obtain ⟨W', a', _, e'⟩ := b
      exact ⟨W ⊔ W', sup_le a a', inferInstance, fun l => Submodule.add_mem_sup (e l) (e' l)⟩
    | smul c _ _ a =>
      obtain ⟨W, a, _, e⟩ := a
      exact ⟨W, a, inferInstance, fun l => W.smul_mem c (e l)⟩
  choose F hF e using @ind_ev _ _ _ β d o
  choose W w1 w2 w3 using fun u : U => A _ (hF u.1 (hU u.2))
  let b := Module.finBasis ℂ U
  refine ⟨⨆ t, W (b t), iSup_le fun _ => w1 _, inferInstance, fun u hu l => ?_⟩
  convert Submodule.sum_mem _ fun t (_ : t ∈ Finset.univ) => Submodule.smul_mem _ (b.repr ⟨u, hu⟩ t)
    (Submodule.mem_iSup_of_mem (p := fun t => W (b t)) t (w3 (b t) l)) using 1
  funext y
  have : ∑ t, b.repr ⟨u, hu⟩ t • (b t).1 = u := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
  rw [← congrFun this]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [e _ (hU (b t).2) _ _ (lev_P o _), mul_left_comm, inv_mul_cancel_left₀ (leviModulus_ne_zero _)]
end
end AutomorphicRepresentationsGL.ShintaniLocalBaseChange
end
end
section
open Matrix PowerSeries Finset
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.ArchimedeanBaseChange
open BadulescuRenardClassification Loc ShintaniLocalBaseChange
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem exp_s (a b : Fin n) (z : 𝕜) (t : ℝ) : (matrixExpGL (single a b z) t).val =
    1 + single a b (if a = b then NormedSpace.exp (t * z) - 1 else t * z) := by
  split_ifs with h
  · subst h
    rw [expG_val, smul_single, ← diagonal_single, Matrix.exp_diagonal]
    ext x y
    by_cases e : x = y
    · subst e
      by_cases e : x = a
      · subst e; simp [Pi.coe_exp]
      · simp [Pi.coe_exp, e, Ne.symm e]
    · rw [diagonal_apply_ne _ e, Matrix.add_apply, one_apply_ne e, single_apply_of_ne _ _ _ _ _ (fun h => e (h.1.symm.trans h.2)),
        add_zero]
  · rw [expG_val, NormedSpace.exp_eq_tsum 𝕜]
    simp only
    rw [tsum_eq_sum (s := range 2) fun m hm => ?_]
    · simp [sum_range_succ, RCLike.real_smul_eq_coe_mul]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m from not_lt.1 (mt mem_range.2 hm))
      rw [pow_add, sq, smul_single, single_mul_single_of_ne _ _ _ _ (Ne.symm h)]; simp
theorem nuCpow_expG_single_of_ne (s : ℂ) {a b : Fin n} (h : a ≠ b) (z : 𝕜) (t : ℝ) : nuCpow s (matrixExpGL (single a b z) t) = 1 := by
  have : (matrixExpGL (single a b z) t).val.det = 1 := by rw [exp_s, if_neg h]; exact det_transvection_of_ne a b h _
  simp [nuCpow, nu, this]
theorem detNormPow_exp_single_I (s : ℂ) (a : Fin n) (t : ℝ) : nuCpow s (matrixExpGL (single a a (RCLike.I : 𝕜)) t) = 1 := detNormPow_eq_one_of_mem_maximalCompact s (mem_unitaryMaximalCompact.2 (by
  have : ((t : 𝕜) • single a a (RCLike.I : 𝕜))ᴴ = ((-t : ℝ) : 𝕜) • single a a (RCLike.I : 𝕜) := by
    simp [conjTranspose_single, ← single_neg]
  rw [expG_val, ← Matrix.exp_conjTranspose, this, ← expG_val, ← expG_val, ← Units.val_mul, ← expG_add]
  simp [expG_zero]))
theorem detNormPow_exp_single_one (s : ℂ) (a : Fin n) (t : ℝ) : nuCpow s (matrixExpGL (single a a (1 : 𝕜)) t) =
    Complex.exp (t * (Module.finrank ℝ 𝕜 * s)) := by
  have : (matrixExpGL (single a a (1 : 𝕜)) t).val.det = (Real.exp t : ℝ) := by
    rw [expG_val, smul_single, ← diagonal_single, Matrix.exp_diagonal, det_diagonal, prod_eq_single a
      (fun b _ e => by simp [Pi.coe_exp, e]) (by simp), Pi.coe_exp, Pi.single_eq_same, smul_eq_mul, ← unitExp_val]; rfl
  change ((nu _ : ℝ) : ℂ) ^ s = _
  rw [ofReal_cpow_eq_exp_log (nu_pos _), nu, this, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos t), Real.log_pow, Real.log_exp]
  congr 1; push_cast; ring
def mulN (s : ℂ) : SmS 𝕜 (Fin n) →ₗ[ℂ] SmS 𝕜 (Fin n) :=
  (LinearMap.mulLeft ℂ ⇑(nuCpow s)).restrict fun _ h => smoothG_mul (smoothG_nuCpow s) h
theorem op_mulN (s w : ℂ) (X) (h : ∀ t, nuCpow s (matrixExpGL X t) = Complex.exp (t * w)) (v : SmS 𝕜 (Fin n)) :
    op isLieStable_smooth X (mulN s v) = mulN s (op isLieStable_smooth X v) + w • mulN s v := Subtype.ext (funext fun g => lD_eq_of_hasDerivAt (by
  change HasDerivAt (fun t => nuCpow s (g * matrixExpGL X t) * v.1 (g * matrixExpGL X t)) (nuCpow s g * lD X v.1 g + w * (nuCpow s g * v.1 g)) 0
  have e (t) : nuCpow s (g * matrixExpGL X t) = nuCpow s g * Complex.exp (t * w) := by rw [map_mul, h]
  simp only [e]
  refine (((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).cexp).const_mul (nuCpow s g)).fun_mul (hasDerivAt_lD_of_smoothG v.2 X g)).congr_deriv ?_
  simp [expG_zero]; ring))
variable (τ : ComplexifiedSimpleFactor 𝕜)
theorem Em_mulN (s c : ℂ) (a b) (v : SmS 𝕜 (Fin n)) :
    mulN s (ShiftedGeneratorMatrix τ isLieStable_smooth (c + s) a b v) = ShiftedGeneratorMatrix τ isLieStable_smooth c a b (mulN s v) := by
  by_cases e : a = b
  · subst e
    simp only [Em_ap, D_ap, if_true, smul_single, smul_eq_mul, mul_one, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      map_smul, op_mulN s _ _ (detNormPow_exp_single_one s a), op_mulN s 0 (single a a (RCLike.I : 𝕜)) (fun t => by simpa using detNormPow_exp_single_I s a t), Module.End.one_apply,
      smul_add, smul_smul, ← mul_assoc, τ.h4, add_smul]
    simp; abel
  · simp [Em_ap, D_ap, e, fun z : 𝕜 => op_mulN s 0 (single a b z) (fun t => by simpa using nuCpow_expG_single_of_ne s e z t)]
theorem SS_finset_sum_eq_prod {ι : Type} (s : Finset ι) (U : ι → Multiset ℂ) : EigenvalueProductSeries (∑ i ∈ s, U i) = ∏ i ∈ s, EigenvalueProductSeries (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EigenvalueProductSeries]
  | insert _ _ h ih => rw [sum_insert h, prod_insert h, ← ih]; simp [EigenvalueProductSeries]
theorem constantCoeff_series_eq_one (U) : constantCoeff (EigenvalueProductSeries U) = 1 := by simp [EigenvalueProductSeries, map_multiset_prod]
section
variable {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
theorem oj (i) : Function.Injective fun a => (o i a).1 := fun _ _ e => (o i).injective (Subtype.ext e)
theorem lev_exp (i) (a b : Fin (m i)) (z : 𝕜) (t) :
    lev o (Pi.mulSingle i (matrixExpGL (single a b z) t)) = matrixExpGL (single (o i a).1 (o i b).1 z) t := Units.ext (by
  ext x y
  rw [exp_s, Matrix.add_apply]
  by_cases e : β.blk x = β.blk y
  · obtain ⟨j, x, rfl⟩ := ex_o o x
    obtain ⟨j', y, rfl⟩ := ex_o o y
    obtain rfl : j = j' := by rwa [blk_o, blk_o] at e
    rw [lev_same]
    by_cases e : j = i
    · subst e
      simp [exp_s, one_apply, single_apply, Subtype.val_inj]
    · rw [Pi.mulSingle_eq_of_ne e, single_apply_of_ne _ _ _ _ _ fun h => e (by rw [← blk_o o j x, ← h.1, blk_o])]
      simp [one_apply, Subtype.val_inj]
  · rw [lev_ne o _ e, one_apply_ne (by rintro rfl; exact e rfl), single_apply_of_ne _ _ _ _ _ fun h => e (by
      rw [← h.1, ← h.2, blk_o, blk_o]), add_zero])
theorem exp_N {a b} (h : β.blk a < β.blk b) (z : 𝕜) (t) : InP β o 1 (matrixExpGL (single a b z) t) := by
  have ne : a ≠ b := by rintro rfl; exact h.false
  refine ⟨fun x y e => ?_, fun i x y => ?_⟩
  · rw [exp_s, Matrix.add_apply, one_apply_ne (by rintro rfl; exact e.false), single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨rfl, rfl⟩; exact (h.trans e).false), add_zero]
  · rw [exp_s, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨rfl, rfl⟩; rw [blk_o, blk_o] at h; exact h.false)]
    simp [one_apply, Subtype.val_inj]
def UnipotentInvariantSmooth : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := {f | SmoothG f ∧ ∀ l p, InP β o l p → ∀ g, f (p * g) = f (lev o l * g)}
  add_mem' a b := ⟨smoothG_add₂ a.1 b.1, fun l p h g => by simp [a.2 l p h, b.2 l p h]⟩
  zero_mem' := ⟨smoothG_const 0, fun _ _ _ _ => rfl⟩
  smul_mem' c _ a := ⟨smoothG_smul c a.1, fun l p h g => by simp [a.2 l p h]⟩
theorem isLieStable_unipotentInvariantSmooth : Cl (UnipotentInvariantSmooth (𝕜 := 𝕜) o) := fun f h => ⟨h.1, fun X => ⟨smoothG_lieDerivative h.1 X, fun l p q g => by
  simp only [lieDerivativeAlong, mul_assoc, h.2 l p q]⟩⟩
def LeviVanishingKernel : Submodule ℂ (UnipotentInvariantSmooth (𝕜 := 𝕜) o) := ⨅ l, LinearMap.ker (LinearMap.proj (lev o l) ∘ₗ (UnipotentInvariantSmooth o).subtype)
theorem mem_leviVanishingKernel {v : UnipotentInvariantSmooth (𝕜 := 𝕜) o} : v ∈ LeviVanishingKernel o ↔ ∀ l, v.1 (lev o l) = 0 := by simp [LeviVanishingKernel]
theorem upd (l : LeviProductGL 𝕜 m) (i y) : Function.update l i y = Function.update l i 1 * Pi.mulSingle i y := by
  funext j; by_cases e : j = i
  · subst e; simp
  · simp [e]
def slc (l : LeviProductGL 𝕜 m) (i) : UnipotentInvariantSmooth (𝕜 := 𝕜) o →ₗ[ℂ] SmS 𝕜 (Fin (m i)) :=
  (LinearMap.funLeft ℂ ℂ (fun y => lev o (Function.update l i 1) * lev o (Pi.mulSingle i y)) ∘ₗ (UnipotentInvariantSmooth o).subtype).codRestrict _
    fun v => by
      have := smoothG_blockSlice o (smoothG_comp v.2.1 (θ := (lev o (Function.update l i 1) * ·)) fun a b =>
        ⟨fun x => ∑ c, (lev o (Function.update l i 1)).val a c * x c b, by fun_prop, fun _ => rfl⟩) i 1
      unfold sl at this
      simp only [mul_one] at this
      exact this
theorem slice_apply₂ (l : LeviProductGL 𝕜 m) (i) (v : UnipotentInvariantSmooth (𝕜 := 𝕜) o) : (slc o l i v).1 (l i) = v.1 (lev o l) := by
  change v.1 (_ * _) = _
  rw [← map_mul, ← upd, Function.update_eq_self]
theorem N_of_mem_VN {v} (h : v ∈ UnipotentInvariantSmooth (𝕜 := 𝕜) o) {a b} (e : β.blk a < β.blk b) (z : 𝕜) (l) : lD (single a b z) v (lev o l) = 0 := lD_eq_of_hasDerivAt (by
  have e (t) : v (lev o l * matrixExpGL (single a b z) t) = v (lev o l) := by
    simpa using h.2 _ _ ((lev_P o l).mul (exp_N o e z t)) 1
  simp only [e]; exact hasDerivAt_const _ _)
include o in
theorem cnt (i) : ((univ.filter (β.blk · < i)).card : ℂ) + β.rho i + ((m i : ℂ) - 1) / 2 = ((n : ℂ) - 1) / 2 := by
  have a := card_filter_add_card_filter_not (s := univ) (β.blk · < i)
  have b := card_filter_add_card_filter_not (s := univ.filter (¬ β.blk · < i)) (i < β.blk ·)
  rw [filter_filter, filter_filter, filter_congr (q := (i < β.blk ·)) fun c _ => by omega,
    filter_congr (p := fun a => ¬ β.blk a < i ∧ ¬ i < β.blk a) (q := (β.blk · = i)) fun c _ => by omega,
    ← Fintype.card_subtype (β.blk · = i), ← (Fintype.card_congr (o i).toEquiv :), Fintype.card_fin] at b
  rw [← b, card_univ, Fintype.card_fin] at a
  rw [SymplecticTransfer.Blocks.rho, ← congrArg (Nat.cast (R := ℂ)) a]; push_cast; ring
end
variable {β : SymplecticTransfer.Blocks n} {d : Fin β.r → Md 𝕜} {o : ∀ i, Fin (d i).1 ≃o β.B i}
theorem ind_le_unipotentInvariantSmooth : ind β d o ≤ UnipotentInvariantSmooth o := Submodule.span_le.2 fun f h => ⟨h.1, fun l p q g => by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  obtain ⟨l', pl, -⟩ := ex_P o hb
  obtain ⟨F, -, e⟩ := h.2.2 k hk
  rw [← mul_assoc, ← mul_assoc, e _ _ (q.mul pl), e _ _ ((lev_P o l).mul pl)]⟩
theorem rightTranslate_mem_ind {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : ∀ f ∈ ind β d o, rt k f ∈ ind β d o := fun _ hf =>
  (Submodule.span_le (p := (ind β d o).comap (rtL k))).2 (fun _ h => InducedSpace.rt h hk) hf
variable {τ}
theorem inf_ind (g : ∀ i, IsGK (d i).2) {U : Fin β.r → Multiset ℂ} (h : ∀ i, Inf τ (d i).2 (U i)) :
    Inf τ (ind β d o) (∑ i, U i) := fun v hv c k => by
  have key (f) (hf : f ∈ ind β d o) := ind_tr o (K := LeviVanishingKernel o) (Em_rel τ (isLieStable_unipotentInvariantSmooth o) c) (fun a b e v => (mem_leviVanishingKernel o).2 fun l => by
      simp [Em_ap, D_ap, show a ≠ b by rintro rfl; exact e.false, op_val, N_of_mem_VN o v.2 e])
    (fun a b e v hv => (mem_leviVanishingKernel o).2 fun l => by
      obtain ⟨j, a, rfl⟩ := ex_o o a
      obtain ⟨j', b, rfl⟩ := ex_o o b
      obtain rfl : j = j' := by rwa [blk_o, blk_o] at e
      have this (z) : lD (single (o j a).1 (o j b).1 z) v.1 (lev o l) = 0 := lD_eq_of_hasDerivAt (by
        simp only [← lev_exp, ← map_mul, (mem_leviVanishingKernel o).1 hv]
        exact hasDerivAt_const _ _)
      rw [Em_ap]; split_ifs <;> simp [D_ap, op_val, this, (mem_leviVanishingKernel o).1 hv])
    (v := ⟨f, ind_le_unipotentInvariantSmooth hf⟩) (fun i => EigenvalueProductSeries ((U i).map (· + (c + ((n : ℂ) - 1) / 2)))) (fun _ => constantCoeff_series_eq_one _) (fun i j => by
      rw [← map_smul]
      refine (Submodule.Quotient.eq _).2 ((mem_leviVanishingKernel o).2 fun l => ?_)
      have e := map_trace_pow_of_intertwining (A := shiftedDiagonalBlock o (ShiftedGeneratorMatrix τ (isLieStable_unipotentInvariantSmooth o) c) i) (B := ShiftedGeneratorMatrix τ isLieStable_smooth (c + (univ.filter (β.blk · < i)).card)) (slc o l i) (fun a b v => by
        rw [← Em_map τ (isLieStable_unipotentInvariantSmooth o) isLieStable_smooth (slc o l i) (fun a => (o i a).1) (oj o i) (fun a b z v => Subtype.ext (funext fun y => by
          change lD _ v.1 _ = deriv (fun t => v.1 (_ * lev o (Pi.mulSingle i (y * matrixExpGL _ t)))) 0
          simp only [Pi.mulSingle_mul, map_mul, lev_exp, ← mul_assoc]; rfl)) (c + (univ.filter (β.blk · < i)).card) a b v]
        by_cases e : a = b <;> simp [shiftedDiagonalBlock, Em_ap, e, one_apply, Subtype.val_inj, add_smul, add_assoc]) j ⟨f, ind_le_unipotentInvariantSmooth hf⟩
      obtain ⟨W, w, -, w'⟩ := slices i (ℂ ∙ f) ((Submodule.span_singleton_le_iff_mem _ _).2 hf)
      have m := (d i).2.smul_mem (dl β (Function.update l i 1)) (w (w' f (Submodule.mem_span_singleton_self f) l))
      have e2 : slc o l i ⟨f, ind_le_unipotentInvariantSmooth hf⟩ = mulN (β.rho i) ⟨_, (g i _ m).1⟩ := Subtype.ext (funext fun y => by
        change f _ = nuCpow _ y * (_ * (_ * _))
        rw [upd l i y, leviModulus_mul, leviModulus_mulSingle, map_mul]
        field_simp [leviModulus_ne_zero, nuCpow_ne_zero])
      rw [e2, ← map_trace_pow_of_intertwining _ (Em_mulN τ _ _), h i _ m, map_smul, ← e2, add_assoc c, add_assoc c, cnt o, ← map_smul, ← sub_eq_zero,
        ← map_sub] at e
      have := congrFun (congrArg Subtype.val e) (l i)
      rwa [slice_apply₂] at this) k
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨b, u, hu, hb, rfl⟩ := iwasawa_decomposition₂ x
  obtain ⟨l, pl, -⟩ := ex_P o hb
  have a := key _ (rightTranslate_mem_ind hu _ hv)
  rw [← map_smul, ← SS_finset_sum_eq_prod] at a
  have a := (mem_leviVanishingKernel o).1 ((Submodule.Quotient.eq _).1 a) l
  rw [← mul_one (lev o l), ← (Subtype.prop (_ : UnipotentInvariantSmooth o)).2 l b pl, mul_one, Submodule.coe_sub, tr_id, Pi.sub_apply, sub_eq_zero] at a
  rw [← Multiset.coe_mapAddMonoidHom, map_sum]
  exact (congrFun (congrArg Subtype.val (rightTranslate_trace_shiftedGenerator_pow τ u c k v)) b).trans a
end AutomorphicRepresentationsGL.ArchimedeanBaseChange
end
end
section
open Matrix PowerSeries Finset
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.ArchimedeanBaseChange
open BadulescuRenardClassification Loc ShintaniLocalBaseChange
theorem per {W : Type} [AddCommGroup W] (c : ℤ → W) (h : ∀ j, c (j + 1) = c j) (N : ℤ) (h0 : c N = 0) (j : ℤ) : c j = 0 := by
  have (i : ℤ) : c (N + i) = 0 := by
    induction i using Int.induction_on with
    | zero => simpa
    | succ i ih => rw [← add_assoc, h, ih]
    | pred i ih => rw [← h, ← ih]; congr 1; ring
  simpa using this (j - N)
theorem far {α : Type} (s : Multiset α) (f : ℤ → α) (h : Function.Injective f) : ∃ N, f N ∉ s := by
  classical
  obtain ⟨N, hN⟩ := (s.toFinset.finite_toSet.preimage h.injOn).infinite_compl.nonempty
  exact ⟨N, by simpa using hN⟩
theorem shiftQuotientSeries_mul_prod (U : Multiset ℂ) : EigenvalueProductSeries U * (U.map fun μ => 1 - C μ * X).prod = (U.map fun μ => 1 - C (μ + 1) * X).prod := by
  rw [EigenvalueProductSeries, ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun μ _ => ?_)
  have : PowerSeries.mk (μ ^ ·) * (1 - C μ * X) = 1 := by
    ext k; cases k <;> simp [mul_sub, ← mul_assoc, coeff_succ_mul_X, coeff_one, pow_succ]
  rw [map_add, map_one]; linear_combination (-X) * this
theorem roots_eq {A B : Multiset ℂ} (c : A.card = B.card)
    (h : (A.map fun μ => 1 - C μ * X).prod = (B.map fun μ => (1 - C μ * X : ℂ⟦X⟧)).prod) : A = B := by
  have e (A : Multiset ℂ) : (A.map fun μ => (1 - C μ * X : ℂ⟦X⟧)).prod =
      ((A.map fun μ => Polynomial.X - Polynomial.C μ).prod.reverse : Polynomial ℂ) := by
    induction A using Multiset.induction_on with
    | empty => simp [Polynomial.reverse]
    | cons a A ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih, Polynomial.reverse_mul_of_domain,
        Polynomial.coe_mul]
      congr 1
      rw [sub_eq_add_neg Polynomial.X, ← map_neg, Polynomial.reverse_add_C]
      simp [Polynomial.reverse, sub_eq_add_neg]
  rw [e, e, Polynomial.coe_inj, Polynomial.reverse, Polynomial.reverse, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card,
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, c] at h
  have := congrArg (fun p => (Polynomial.reflect B.card p).roots) h
  simpa [Polynomial.roots_multiset_prod_X_sub_C] using this
theorem eq_of_shiftQuotientSeries_eq {U U' : Multiset ℂ} (h : EigenvalueProductSeries U = EigenvalueProductSeries U') : U = U' := by
  classical
  have e : U.map (· + 1) + U' = U'.map (· + 1) + U := roots_eq (by simp [add_comm]) (by
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Function.comp_def, ← shiftQuotientSeries_mul_prod, h]; ring)
  refine Multiset.ext.2 fun z => ?_
  obtain ⟨N, hN⟩ := far (U + U') (fun j => z + j) fun a b e => by simpa using e
  have := per (fun j : ℤ => (U.count (z + j) : ℤ) - U'.count (z + j)) (fun j => by
    have := congrArg (Multiset.count (z + j + 1)) e
    simp only [Multiset.count_add, Multiset.count_map_eq_count' _ _ (add_left_injective (1 : ℂ))] at this
    push_cast; rw [← add_assoc]; omega) N (by
      rw [Multiset.mem_add, not_or] at hN
      simp [Multiset.count_eq_zero.2 hN.1, Multiset.count_eq_zero.2 hN.2]) 0
  simp only [Int.cast_zero, add_zero] at this; omega
theorem characters_eq_of_exponents_eq_of_abs_re_lt_half {φ ψ : Multiset (ℤ × ℂ)} (s : ∀ a ∈ φ, |a.2.re| < 1 / 2) (s' : ∀ a ∈ ψ, |a.2.re| < 1 / 2)
    (hp : pz φ = pz ψ) (hq : antiholomorphicExponents φ = antiholomorphicExponents ψ) : φ = ψ := by
  classical
  have two (θ : Multiset (ℤ × ℂ)) (s : ∀ a ∈ θ, |a.2.re| < 1 / 2) (ε : ℤ) (hε : ε * ε = 1) (k : ℤ) (u : ℂ) (h1 : -1 / 2 ≤ u.re) (h2 : u.re < 0) :
      (θ.map fun a => a.2 + (ε : ℂ) * (a.1 : ℂ) / 2).count (u + ε * k / 2) = θ.count (k, u) + θ.count (k - ε, u + 1 / 2) := by
    induction θ using Multiset.induction_on with
    | empty => simp
    | cons a θ ih =>
      rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons,
        ih fun b hb => s b (Multiset.mem_cons_of_mem hb)]
      have b := abs_lt.1 (s a (Multiset.mem_cons_self _ _))
      have hε' : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
      by_cases e : u + ε * k / 2 = a.2 + (ε : ℂ) * (a.1 : ℂ) / 2
      · have e' : a.2 = u + ((ε * (k - a.1) : ℤ) : ℂ) / 2 := by push_cast; linear_combination -e
        have r := congrArg Complex.re e'
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re] at r
        have l1 : (-1 : ℝ) < (ε * (k - a.1) : ℤ) := by linarith
        have l2 : ((ε * (k - a.1) : ℤ) : ℝ) < 2 := by linarith
        have l1 : -1 < ε * (k - a.1) := by exact_mod_cast l1
        have l2 : ε * (k - a.1) < 2 := by exact_mod_cast l2
        rcases (by omega : ε * (k - a.1) = 0 ∨ ε * (k - a.1) = 1) with z | z
        · have : a = (k, u) := Prod.ext (by linear_combination -ε * z + (k - a.1) * hε) (by simpa [z] using e')
          subst this; simp; omega
        · have : a = (k - ε, u + 1 / 2) := Prod.ext (by linear_combination -ε * z + (k - a.1) * hε) (by simpa [z] using e')
          subst this; simp [e]; omega
      · rw [if_neg e, if_neg (by rintro rfl; exact e rfl), if_neg (by
          rintro rfl; exact e (by push_cast; linear_combination hε' / 2))]; omega
  let c : ℤ × ℂ → ℤ := fun a => (φ.count a : ℤ) - ψ.count a
  have rel (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (k : ℤ) (u : ℂ) (h1 : -1 / 2 ≤ u.re) (h2 : u.re < 0) :
      c (k, u) = -c (k - ε, u + 1 / 2) := by
    have e : φ.map (fun a => a.2 + (ε : ℂ) * (a.1 : ℂ) / 2) = ψ.map fun a => a.2 + (ε : ℂ) * (a.1 : ℂ) / 2 := by
      rcases hε with rfl | rfl
      · simpa [pz] using hp
      · simpa [antiholomorphicExponents, sub_eq_add_neg, neg_div] using hq
    have a := two φ s ε (by rcases hε with rfl | rfl <;> rfl) k u h1 h2
    rw [e, two ψ s' ε (by rcases hε with rfl | rfl <;> rfl) k u h1 h2] at a
    simp only [c]; omega
  have pos (k : ℤ) (u : ℂ) (h1 : -1 / 2 ≤ u.re) (h2 : u.re < 0) : c (k, u + 1 / 2) = 0 := by
    obtain ⟨N, hN⟩ := far (φ + ψ) (fun j => (k + 2 * j, u + 1 / 2)) fun a b e => by simpa using e
    simpa using per (fun j : ℤ => c (k + 2 * j, u + 1 / 2)) (fun j => by
      have a := rel 1 (.inl rfl) (k + 2 * j + 1) u h1 h2
      rw [rel (-1) (.inr rfl) _ u h1 h2, neg_inj, add_sub_cancel_right] at a
      rw [← a]; congr 2; ring) N (by
      rw [Multiset.mem_add, not_or] at hN
      simp only [c, Multiset.count_eq_zero.2 hN.1, Multiset.count_eq_zero.2 hN.2, sub_self]) 0
  refine Multiset.ext.2 fun ⟨k, u⟩ => ?_
  by_cases b : |u.re| < 1 / 2
  · suffices c (k, u) = 0 by simp only [c] at this; omega
    have b := abs_lt.1 b
    rcases lt_or_ge u.re 0 with l | l
    · rw [rel 1 (.inl rfl) k u (by linarith) l, pos _ u (by linarith) l, neg_zero]
    · simpa using pos k (u - 1 / 2) (by simp; linarith) (by simp; linarith)
  · rw [Multiset.count_eq_zero.2 fun h => b (s _ h), Multiset.count_eq_zero.2 fun h => b (s' _ h)]
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {τ : ComplexifiedSimpleFactor 𝕜} {M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)}
theorem Inf.uniq {U U'} (h : Inf τ M U) (h' : Inf τ M U') (s : ∀ f ∈ M, SmoothG f) (i : M ≠ ⊥) : U = U' := by
  obtain ⟨f, hf, f0⟩ := (Submodule.ne_bot_iff _).1 i
  refine Multiset.map_injective (add_left_injective (0 + ((n : ℂ) - 1) / 2)) (eq_of_shiftQuotientSeries_eq (PowerSeries.ext fun k => ?_))
  cases k with
  | zero => simp [constantCoeff_series_eq_one]
  | succ k =>
    exact neg_inj.1 (smul_left_injective ℂ (show (⟨f, s f hf⟩ : SmS 𝕜 (Fin n)) ≠ 0 from fun e => f0 (congrArg Subtype.val e))
      ((h _ hf 0 k).symm.trans (h' _ hf 0 k)))
theorem inf_one {M : Submodule ℂ (GL (Fin 1) 𝕜 → ℂ)} {s s' : ℂ} (h : ∀ f ∈ M, lD (diagonal fun _ => 1) f = s • f)
    (h' : τ.γ = 0 ∨ ∀ f ∈ M, lD (diagonal fun _ => RCLike.I) f = s' • f) : Inf τ M {τ.α * s + τ.γ * s'} := fun v hv c k => by
  have e (z : 𝕜) : single (0 : Fin 1) 0 z = diagonal fun _ => z := by ext a b; simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
  have a : ShiftedGeneratorMatrix τ isLieStable_smooth c 0 0 v = (τ.α * s + τ.γ * s' + c) • v := Subtype.ext (by
    rw [← e] at h h'
    rcases h' with h' | h' <;> simp [Em_ap, D_ap, op_val, h _ hv, h', hv, add_smul, mul_smul])
  have b : (ShiftedGeneratorMatrix τ isLieStable_smooth c ^ k) 0 0 v = (τ.α * s + τ.γ * s' + c) ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', mul_apply, ih, a, smul_smul, mul_comm]
  simp [trace, b, EigenvalueProductSeries, coeff_succ_X_mul, coeff_one]
theorem inf_PR' {β : SymplecticTransfer.Blocks n} (o : ∀ i, Fin 1 ≃o β.B i) {χ : Fin β.r → 𝕜 → ℂ} (h1 : ∀ a, χ a 1 = 1) {u : Fin β.r → ℂ}
    (h : ∀ a, Inf τ (Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => χ a)) {u a}) :
    Inf τ (PrincipalSeriesSubmodule₂ fun x => χ (β.blk x)) (univ.val.map u) := by
  have e : ind β (fun i => chM (χ i)) o = PrincipalSeriesSubmodule₂ fun x => χ (β.blk x) :=
    (stage' (m := fun _ => 1) o (χ := fun x => χ (β.blk x)) (C := fun _ => ⊤)
    (fun _ => h1 _) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) fun i => by
      simp only [span_principalSeriesKFinite, inf_top_eq, (o i _).2]).trans (by simp [span_principalSeriesKFinite])
  have e2 : ∑ i, ({u i} : Multiset ℂ) = univ.val.map u := (Multiset.bind_singleton _ _ :)
  rw [← e, ← e2]
  exact inf_ind (d := fun i => chM (χ i)) (fun _ => isGK_span_prin) h
theorem infinitesimalCharacter_principalSeries {χ : Fin n → 𝕜 → ℂ} (h1 : ∀ a, χ a 1 = 1) {u : Fin n → ℂ}
    (h : ∀ a, Inf τ (Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => χ a)) {u a}) : Inf τ (PrincipalSeriesSubmodule₂ χ) (univ.val.map u) :=
  inf_PR' (β := ⟨n, id, monotone_id, Function.surjective_id⟩) (fun i =>
    monoEquivOfFin _ (Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun x => Subtype.ext x.2⟩)) h1 h
def tR : ComplexifiedSimpleFactor ℝ := ⟨1, 0, Complex.ofRealHom, by simp, by simp, by simp, by simp⟩
def tP : ComplexifiedSimpleFactor ℂ := ⟨1 / 2, -Complex.I / 2, RingHom.id _, fun c => by simp [Complex.ext_iff]; constructor <;> ring,
  fun c => by simp [Complex.ext_iff]; constructor <;> ring, by simp [Complex.ext_iff]; ring, by simp⟩
def tQ : ComplexifiedSimpleFactor ℂ := ⟨1 / 2, Complex.I / 2, starRingEnd _, fun c => by simp [Complex.ext_iff]; constructor <;> ring,
  fun c => by simp [Complex.ext_iff]; constructor <;> ring, by simp [Complex.ext_iff]; ring, by simp⟩
theorem inf_R (e : Fin n → ℕ) (u : Fin n → ℂ) : Inf tR (PrincipalSeriesSubmodule₂ fun a => chR (e a) (u a)) (univ.val.map u) :=
  infinitesimalCharacter_principalSeries (fun _ => by simp [chR]) fun a => by simpa [tR] using inf_one (τ := tR) (s' := 0) (lieDerivative_one_realChar (e a) (u a)) (.inl rfl)
theorem inf_C (a : Fin n → ℤ × ℂ) : Inf tP (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) (pz (univ.val.map a)) ∧
    Inf tQ (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) (antiholomorphicExponents (univ.val.map a)) := by
  simp only [pz, antiholomorphicExponents, Multiset.map_map]
  refine ⟨infinitesimalCharacter_principalSeries (fun _ => by simp [chC]) fun i => ?_, infinitesimalCharacter_principalSeries (fun _ => by simp [chC]) fun i => ?_⟩
  · convert inf_one (τ := tP) (chC_one (a i).1 (a i).2) (.inr (lieDerivative_I_complexChar _ _)) using 2
    simp only [tP, Function.comp]; linear_combination ((a i).1 / 2 : ℂ) * Complex.I_mul_I
  · convert inf_one (τ := tQ) (chC_one (a i).1 (a i).2) (.inr (lieDerivative_I_complexChar _ _)) using 2
    simp only [tQ, Function.comp]; linear_combination -((a i).1 / 2 : ℂ) * Complex.I_mul_I
end AutomorphicRepresentationsGL.ArchimedeanBaseChange
end
end
