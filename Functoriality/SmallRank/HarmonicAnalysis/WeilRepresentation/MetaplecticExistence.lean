import Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
import Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.SchwartzSpace
import Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.OpenCell
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
section
open MeasureTheory Filter Topology Matrix SchwartzMap FourierTransform
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.RealWeilRepresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {n : ℕ} (α : ℝ)
abbrev S (n : ℕ) := 𝓢(Fin n → ℝ, ℂ)
abbrev SchwartzEndomorphisms (n : ℕ) := Module.End ℂ (S n)
def ps : AddChar ℝ Circle := Real.fourierChar.mulShift α
theorem ps_coe (x : ℝ) : (ps α x : ℂ) = Complex.exp ((2 * Real.pi * (α * x) : ℝ) * Complex.I) := by
  simp [ps, Real.fourierChar_apply]
theorem schwartzEndomorphisms_ext {A B : SchwartzEndomorphisms n} (h : ∀ Φ x, A Φ x = B Φ x) : A = B := LinearMap.ext fun Φ => SchwartzMap.ext (h Φ)
theorem hasTemperateGrowth_ps {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} (hf : f.HasTemperateGrowth) :
    (fun x => (ps α (f x) : ℂ)).HasTemperateGrowth := by
  simp only [ps_coe]; exact hasTemperateGrowth_exp_mul_I₂ ((Function.HasTemperateGrowth.const _).mul ((Function.HasTemperateGrowth.const _).mul hf))
theorem hasTemperateGrowth_fintype_sum {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] {f : ι → V → ℝ}
    (h : ∀ i, (f i).HasTemperateGrowth) : (fun x => ∑ i, f i x).HasTemperateGrowth := by
  simpa [Finset.sum_fn] using Function.HasTemperateGrowth.sum (s := Finset.univ) fun i _ => h i
def QuadraticCharacterFunction (p : (Fin n → Fin n → ℝ) × (Fin n → ℝ)) : ℂ := ps α ((∑ j, (∑ i, p.2 i * p.1 i j) * p.2 j) * 2⁻¹)
def opN (b : Sym n ℝ) : SchwartzEndomorphisms n := (smulLeftCLM ℂ fun x => QuadraticCharacterFunction α (b.1, x)).toLinearMap
theorem opN_apply (b : Sym n ℝ) (Φ x) : opN α b Φ x = ps α ((x ᵥ* b.1) ⬝ᵥ x / 2) * Φ x := by
  have : (fun x : Fin n → ℝ => QuadraticCharacterFunction α (b.1, x)).HasTemperateGrowth :=
    hasTemperateGrowth_ps α ((hasTemperateGrowth_fintype_sum fun j => (hasTemperateGrowth_fintype_sum fun i => (hasTemperateGrowth_apply i).mul (.const _)).mul (hasTemperateGrowth_apply j)).mul (.const _))
  exact smulLeftCLM_apply_apply this Φ x
def vm (a : GL (Fin n) ℝ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := LinearEquiv.toContinuousLinearEquiv
  { a.val.vecMulLinear with
    invFun := fun x => x ᵥ* (a⁻¹).val
    left_inv := fun x => by simp [vecMul_vecMul]
    right_inv := fun x => by simp [vecMul_vecMul] }
def sq (a : GL (Fin n) ℝ) : ℂ := (|a.val.det| ^ (1 / 2 : ℝ) : ℝ)
theorem sq_sq (a : GL (Fin n) ℝ) : sq a * sq a = (|a.val.det| : ℝ) := by
  rw [sq, ← Complex.ofReal_mul, ← Real.rpow_add (abs_pos.2 a.det_ne_zero)]; norm_num
def opM : GL (Fin n) ℝ →* SchwartzEndomorphisms n where
  toFun a := sq a • (compCLMOfContinuousLinearEquiv ℂ (vm a)).toLinearMap
  map_one' := schwartzEndomorphisms_ext fun Φ x => by simp [sq, vm]
  map_mul' a b := schwartzEndomorphisms_ext fun Φ x => by
    simp [sq, vm, abs_mul, Real.mul_rpow, vecMul_vecMul, mul_assoc, mul_left_comm]
theorem opM_apply (a : GL (Fin n) ℝ) (Φ x) : opM a Φ x = sq a * Φ (x ᵥ* a.val) := rfl
theorem integral_comp_vecMul (a : GL (Fin n) ℝ) (f : (Fin n → ℝ) → ℂ) : ∫ x, f (x ᵥ* a.val) = ((|a.val.det|⁻¹ : ℝ) : ℂ) * ∫ x, f x := by
  have := integral_map_equiv (μ := volume) (vm a).toHomeomorph.toMeasurableEquiv f
  rw [show ⇑(vm a).toHomeomorph.toMeasurableEquiv = toLin' a.valᵀ from funext fun x => (mulVec_transpose a.val x).symm,
    Real.map_matrix_volume_pi_eq_smul_volume_pi (by simp [a.det_ne_zero]), integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), det_transpose, abs_inv] at this
  simpa [mulVec_transpose] using this.symm
def ρ (a : Fin n ⊕ Fin n → ℝ) : SchwartzEndomorphisms n := (smulLeftCLM ℂ fun x => (ps α (x ⬝ᵥ (fun i => a (.inr i)) +
  ⅟2 * ((fun i => a (.inl i)) ⬝ᵥ fun i => a (.inr i))) : ℂ)).toLinearMap * (compSubConstCLM ℂ (-fun i => a (.inl i))).toLinearMap
theorem ρ_apply (a) (Φ : S n) : ⇑(ρ α a Φ) = CellEstimates.heis (ps α) a Φ := funext fun x => by
  have : (fun x : Fin n → ℝ => (ps α (x ⬝ᵥ (fun i => a (.inr i)) +
      ⅟2 * ((fun i => a (.inl i)) ⬝ᵥ fun i => a (.inr i))) : ℂ)).HasTemperateGrowth :=
    hasTemperateGrowth_ps α ((hasTemperateGrowth_fintype_sum fun i => (hasTemperateGrowth_apply i).mul (.const _)).add (.const _))
  refine (smulLeftCLM_apply_apply this _ x).trans ?_
  simp [CellEstimates.heis]
abbrev eE (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
def F0 : S n →L[ℂ] S n := (compCLMOfContinuousLinearEquiv ℂ (eE n)).comp ((fourierTransformCLM ℂ).comp
  (compCLMOfContinuousLinearEquiv ℂ (eE n).symm))
theorem int_E (f : EuclideanSpace ℝ (Fin n) → ℂ) : ∫ x, f x = ∫ x, f (eE n x) :=
  ((PiLp.volume_preserving_toLp (Fin n)).integral_comp (eE n).toHomeomorph.measurableEmbedding f).symm
theorem four_E (f : (Fin n → ℝ) → ℂ) (y) : 𝓕 (fun x => f ((eE n).symm x)) (eE n y) = ∫ x, f x * ps (-1) (x ⬝ᵥ y) := by
  rw [Real.fourier_eq, int_E]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  simp [ps, Circle.smul_def, PiLp.inner_apply, dotProduct, mul_comm]
theorem F0_apply (Φ : S n) (y) : F0 Φ y = ∫ x, Φ x * ps (-1) (x ⬝ᵥ y) := four_E Φ y
def ip (Φ Ψ : S n) : ℂ := ∫ x, starRingEnd ℂ (Φ x) * Ψ x
theorem ip_F0_F0 (Φ Ψ : S n) : ip (F0 Φ) (F0 Ψ) = ip Φ Ψ := by
  have := integral_inner_fourier_fourier (compCLMOfContinuousLinearEquiv ℂ (eE n).symm Φ)
    (compCLMOfContinuousLinearEquiv ℂ (eE n).symm Ψ)
  simp only [int_E, RCLike.inner_apply'] at this
  exact this
variable {α} (h : α ≠ 0)
def sc (n : ℕ) : GL (Fin n) ℝ := dg fun _ => Units.mk0 (-α) (neg_ne_zero.2 h)
def opW : SchwartzEndomorphisms n := opM (sc h n) * F0.toLinearMap
def cW (α : ℝ) (n : ℕ) : ℂ := ((|α| ^ n) ^ (1 / 2 : ℝ) : ℝ)
theorem opW_apply (Φ : S n) (y) : opW h Φ y = cW α n * ∫ x, Φ x * ps α (x ⬝ᵥ y) := by
  have : y ᵥ* (sc h n).val = -α • y := by funext i; simp [sc, diagonalGL_val, vecMul_diagonal, mul_comm]
  rw [opW, Module.End.mul_apply, opM_apply, ContinuousLinearMap.coe_coe, F0_apply, this]
  simp [sq, cW, sc, diagonalGL_val, ps]
def Uni (A : SchwartzEndomorphisms n) : Prop := ∀ Φ Ψ, ip (A Φ) (A Ψ) = ip Φ Ψ
theorem Uni.mul {A B : SchwartzEndomorphisms n} (a : Uni A) (b : Uni B) : Uni (A * B) := fun Φ Ψ => (a _ _).trans (b _ _)
theorem cc (z : Circle) : starRingEnd ℂ z * z = 1 := by rw [mul_comm, Complex.mul_conj, Circle.normSq_coe]; simp
theorem uni_M (a : GL (Fin n) ℝ) : Uni (opM a) := fun Φ Ψ => by
  have : starRingEnd ℂ (sq a) = sq a := Complex.conj_ofReal _
  simp only [ip, opM_apply, map_mul, this, mul_mul_mul_comm (sq a), sq_sq, integral_const_mul]
  rw [integral_comp_vecMul a fun x => starRingEnd ℂ (Φ x) * Ψ x, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (abs_pos.2 a.det_ne_zero).ne']; simp
theorem uni_N (b : Sym n ℝ) : Uni (opN α b) := fun Φ Ψ => by
  simp only [ip, opN_apply, map_mul, mul_mul_mul_comm (starRingEnd ℂ _) _ (_ : Circle), cc, one_mul]
theorem uni_W : Uni (opW h : SchwartzEndomorphisms n) := (uni_M _).mul ip_F0_F0
include h in
theorem four_inj {f : (Fin n → ℝ) → ℂ} (c : Continuous f) (i : Integrable f) (z : ∀ y, ∫ x, f x * ps α (x ⬝ᵥ y) = 0) :
    f = 0 := by
  have e : 𝓕 (fun x => f ((eE n).symm x)) = 0 := funext fun y => by
    obtain ⟨y, rfl⟩ := (eE n).surjective y
    have := z ((-α⁻¹) • y)
    rw [four_E]; simpa [ps, h] using this
  have := (c.comp (eE n).symm.continuous).fourierInv_fourier_eq
    (((PiLp.volume_preserving_ofLp (Fin n)).integrable_comp i.1).2 i) (by
      rw [show f ∘ _ = fun x => f ((eE n).symm x) from rfl, e]; exact integrable_zero _ _ _)
  rw [show f ∘ _ = fun x => f ((eE n).symm x) from rfl, e] at this
  funext x
  have := (congrFun this (eE n x)).symm
  simp only [ContinuousLinearEquiv.symm_apply_apply] at this
  simpa [Real.fourierInv_eq] using this
include h in
theorem schur {A : SchwartzEndomorphisms n} (u : Uni A) (c : ∀ a, A * ρ α a = ρ α a * A) : ∃ z : ℂ, A = z • 1 := by
  have k : ∀ (Φ Ψ : S n) a x, starRingEnd ℂ (A Ψ x) * A Φ (x + a) = starRingEnd ℂ (Ψ x) * Φ (x + a) := fun Φ Ψ a => by
    have i : ∀ Φ Ψ : S n, Integrable fun x => starRingEnd ℂ (Ψ x) * Φ (x + a) := fun Φ Ψ =>
      (Φ.integrable.comp_add_right a).bdd_mul (c := SchwartzMap.seminorm ℂ 0 0 Ψ)
        (Complex.continuous_conj.comp Ψ.continuous).aestronglyMeasurable
        (.of_forall fun x => by simpa using norm_le_seminorm ℂ Ψ x)
    have cn : ∀ Φ Ψ : S n, Continuous fun x => starRingEnd ℂ (Ψ x) * Φ (x + a) := fun Φ Ψ => by
      have := Φ.continuous; have := Ψ.continuous; fun_prop
    refine fun x => sub_eq_zero.1 (congrFun (four_inj h ((cn _ _).sub (cn _ _)) ((i _ _).sub (i _ _)) fun y => ?_) x)
    have := u Ψ (ρ α (Sum.elim a y) Φ)
    rw [← Module.End.mul_apply, c, Module.End.mul_apply] at this
    simp only [ip, ρ_apply, CellEstimates.heis_elim, AddChar.map_add_eq_mul, Circle.coe_mul] at this
    have j : ∀ Φ Ψ : S n, Integrable fun x => starRingEnd ℂ (Ψ x) * Φ (x + a) * ps α (x ⬝ᵥ y) := fun Φ Ψ =>
      (i Φ Ψ).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by rw [funext fun x => ps_coe α (x ⬝ᵥ y)]; fun_prop))
        (.of_forall fun x => (Circle.norm_coe _).le)
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (j _ _) (j _ _), sub_eq_zero]
    refine mul_left_cancel₀ (Circle.coe_ne_zero (ps α (⅟2 * (a ⬝ᵥ y)))) ?_
    simp only [← integral_const_mul]
    exact (integral_congr_ae (.of_forall fun x => by ring)).trans (this.trans (integral_congr_ae (.of_forall fun x => by ring)))
  have g := k (gauss n one_pos) (gauss n one_pos) 0 0
  have g0 : gauss n one_pos 0 = 1 := by simp [gauss_apply]
  refine ⟨A (gauss n one_pos) 0, schwartzEndomorphisms_ext fun Φ x => ?_⟩
  have := k Φ (gauss n one_pos) x 0
  simp only [zero_add, add_zero, g0, map_one, one_mul] at g this
  simp only [LinearMap.smul_apply, Module.End.one_apply, SchwartzMap.smul_apply, smul_eq_mul]
  rw [← this, ← mul_assoc, mul_comm _ (starRingEnd ℂ _), g, one_mul]
end LocalHarmonicAnalysis.RealWeilRepresentation
end
end
section
open MeasureTheory Filter Topology Matrix SchwartzMap
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.RealWeilRepresentation
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.WeilRepresentationPresentation
variable {n : ℕ} {α : ℝ} (h : α ≠ 0)
def IsHeisenbergIntertwiner (α : ℝ) (g : Sp n ℝ) (A : SchwartzEndomorphisms n) : Prop := ∀ a, A * ρ α a = ρ α (a ᵥ* (g⁻¹).val) * A
theorem IsHeisenbergIntertwiner.mul {g g' : Sp n ℝ} {A A'} (a : IsHeisenbergIntertwiner α g A) (b : IsHeisenbergIntertwiner α g' A') : IsHeisenbergIntertwiner α (g * g') (A * A') :=
  fun x => by rw [mul_assoc, b, ← mul_assoc, a, _root_.mul_inv_rev, Submonoid.coe_mul, vecMul_vecMul, mul_assoc]
theorem fn_ext {A B : SchwartzEndomorphisms n} (h : ∀ Φ, ⇑(A Φ) = ⇑(B Φ)) : A = B := schwartzEndomorphisms_ext fun Φ x => congrFun (h Φ) x
theorem itw_mS_opM (a : GL (Fin n) ℝ) : IsHeisenbergIntertwiner α (mS a) (opM a) := fun r => fn_ext fun Φ => by
  have o : ∀ Ψ : S n, ⇑(opM a Ψ) = CellEstimates.omM (sq a) a.val Ψ := fun Ψ => rfl
  rw [← siegelLevi_inv, siegelLevi_val, inv_inv, Module.End.mul_apply, Module.End.mul_apply, o, ρ_apply, ρ_apply, o]
  exact CellEstimates.weilLevi_heisenberg _ _ a.val (a⁻¹).val (by simp) Φ r
theorem itw_nS_opN (b : Sym n ℝ) : IsHeisenbergIntertwiner α (nS b) (opN α b) := fun r => fn_ext fun Φ => by
  have o : ∀ Ψ : S n, ⇑(opN α b Ψ) = CellEstimates.omN (ps α) b.1 Ψ := fun Ψ => funext fun y => by
    rw [opN_apply, CellEstimates.omN, invOf_eq_inv, inv_mul_eq_div, dotProduct_mulVec]
  rw [← siegelUnipotent_neg₂, siegelUnipotent_val, Module.End.mul_apply, Module.End.mul_apply, o, ρ_apply, ρ_apply, o]
  exact CellEstimates.weilUnipotent_heisenberg _ b.1 b.2 Φ r
theorem itw_wSp_opW : IsHeisenbergIntertwiner α (wSp n ℝ) (opW h) := fun r => fn_ext fun Φ => by
  have o : ∀ Ψ : S n, ⇑(opW h Ψ) = CellEstimates.omW volume (ps α) (cW α n) Ψ := fun Ψ => funext (opW_apply h Ψ)
  rw [wSp_inv_val, Module.End.mul_apply, Module.End.mul_apply, o, ρ_apply, ρ_apply, o]
  exact CellEstimates.weilWeylElement_heisenberg _ _ _ Φ r
theorem N_add (b b' : Sym n ℝ) : opN α (b + b') = opN α b * opN α b' := schwartzEndomorphisms_ext fun Φ x => by
  simp [opN_apply, vecMul_add, add_div, AddChar.map_add_eq_mul, mul_assoc]
theorem N_zero : opN α (0 : Sym n ℝ) = 1 := schwartzEndomorphisms_ext fun Φ x => by simp [opN_apply]
def g0 (n : ℕ) : S n := gauss n (mul_pos Real.pi_pos (abs_pos.2 h))
theorem g0_zero : g0 h n 0 = 1 := by simp [g0, gauss_apply]
theorem uni_ne {A : SchwartzEndomorphisms n} (u : Uni A) : A (g0 h n) ≠ 0 := fun z => by
  have := u (g0 h n) (g0 h n)
  simp only [z, ip, SchwartzMap.zero_apply, mul_zero, integral_zero, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
    integral_complex_ofReal] at this
  have c : Continuous fun x => Complex.normSq (g0 h n x) := Complex.continuous_normSq.comp (g0 h n).continuous
  have i : Integrable fun x => Complex.normSq (g0 h n x) := by
    simpa only [Complex.normSq_eq_norm_sq] using ((g0 h n).memLp 2 volume).integrable_norm_pow two_ne_zero
  exact (integral_pos_of_integrable_nonneg_nonzero (x := 0) c i (fun _ => Complex.normSq_nonneg _)
    (by simp [g0_zero])).ne (by simpa using Complex.ofReal_injective this)
def sg (x : ℝ) : ℝ := if 0 < x then 1 else -1
def gg (α : ℝ) (t : ℝˣ) : ℂˣ := Units.mk0 (⟨1, sg (α * t)⟩ / Real.sqrt 2) (div_ne_zero
  (fun e => one_ne_zero (congrArg Complex.re e)) (by simp))
def IsScalarMultipleUnitary (A : SchwartzEndomorphisms n) : Prop := ∃ w : ℂ, w ≠ 0 ∧ Uni (w • A)
theorem Uni.conf {A : SchwartzEndomorphisms n} (u : Uni A) : IsScalarMultipleUnitary A := ⟨1, one_ne_zero, by simpa using u⟩
include h in
theorem schur' {A : SchwartzEndomorphisms n} (u : IsScalarMultipleUnitary A) (c : IsHeisenbergIntertwiner α 1 A) : ∃ z : ℂˣ, A = z.val • 1 := by
  obtain ⟨w, w0, u⟩ := u
  obtain ⟨z, hz⟩ := schur h u fun a => by
    have := c a
    rw [inv_one, OneMemClass.coe_one, vecMul_one] at this
    rw [smul_mul_assoc, this, mul_smul_comm]
  have z0 : z ≠ 0 := by rintro rfl; exact uni_ne h u (by simp [hz])
  exact ⟨Units.mk0 (w⁻¹ * z) (by simp [w0, z0]), by rw [Units.val_mk0, mul_smul, ← hz, smul_smul, inv_mul_cancel₀ w0, one_smul]⟩
theorem W_unit : IsUnit (opW h : SchwartzEndomorphisms n) := by
  have sq : (dg fun _ : Fin n => (-1 : ℝˣ)) * (dg fun _ => -1) = 1 := by
    rw [← diagonalGL_mul₂, ← diagonalGL_one₃]; congr 1; funext; simp
  have := ((itw_wSp_opW h).mul (itw_wSp_opW h)).mul (itw_mS_opM (dg fun _ : Fin n => -1))
  rw [wSp_sq, ← siegelLevi_mul, sq, siegelLevi_one₂] at this
  obtain ⟨z, hz⟩ := schur' h (((uni_W h).mul (uni_W h)).mul (uni_M _)).conf this
  have : IsUnit (opW h * opW h * opM (dg fun _ : Fin n => -1) : SchwartzEndomorphisms n) := by
    rw [hz, ← Algebra.algebraMap_eq_smul_one]; exact z.isUnit.map _
  have := this.mul ((Group.isUnit (dg fun _ : Fin n => (-1 : ℝˣ))⁻¹).map opM)
  rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at this
  exact ((Commute.refl (opW h : SchwartzEndomorphisms n)).isUnit_mul_iff.1 this).1
def E (α : ℝ) (n : ℕ) : Subgroup (Sp n ℝ × (SchwartzEndomorphisms n)ˣ) where
  carrier := {x | IsHeisenbergIntertwiner α x.1 x.2.val ∧ IsScalarMultipleUnitary x.2.val}
  one_mem' := ⟨fun a => by simp, Uni.conf fun _ _ => rfl⟩
  mul_mem' := fun ⟨a, w, w0, u⟩ ⟨b, w', w1, u'⟩ => ⟨a.mul b, w * w', mul_ne_zero w0 w1, by
    simpa [smul_smul, mul_comm] using u.mul u'⟩
  inv_mem' := fun {x} ⟨hx, w, w0, u⟩ => ⟨fun a => by
    have := hx (a ᵥ* x.1.val)
    rw [vecMul_vecMul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, vecMul_one] at this
    rw [Prod.fst_inv, Prod.snd_inv, inv_inv, Units.eq_mul_inv_iff_mul_eq, mul_assoc, ← this, Units.inv_mul_cancel_left],
    w⁻¹, inv_ne_zero w0, fun Φ Ψ => by
      rw [← u]; simp [← Module.End.mul_apply, smul_smul, w0]⟩
def pE : E α n →* Sp n ℝ := (MonoidHom.fst _ _).comp (E α n).subtype
def ω : E α n →* SchwartzEndomorphisms n := (Units.coeHom _).comp ((MonoidHom.snd _ _).comp (E α n).subtype)
def zE : ℂˣ →* E α n := MonoidHom.codRestrict
  (MonoidHom.prod 1 (Units.map (algebraMap ℂ (SchwartzEndomorphisms n)).toMonoidHom)) _ fun z => ⟨fun a => by simp [Algebra.commutes],
    (z⁻¹).val, Units.ne_zero _, fun Φ Ψ => by simp [smul_smul]⟩
def eM : GL (Fin n) ℝ →* E α n :=
  MonoidHom.codRestrict (MonoidHom.prod siegelLeviHom₂ opM.toHomUnits) _ fun a => ⟨itw_mS_opM a, (uni_M a).conf⟩
def eN (b : Sym n ℝ) : E α n :=
  ⟨(nS b, ⟨opN α b, opN α (-b), by rw [← N_add, add_neg_cancel, N_zero],
    by rw [← N_add, neg_add_cancel, N_zero]⟩), itw_nS_opN b, (uni_N b).conf⟩
def eW : E α n := ⟨(wSp n _, (W_unit h).unit), itw_wSp_opW h, (uni_W h).conf⟩
end LocalHarmonicAnalysis.RealWeilRepresentation
end
end
section
open MeasureTheory Filter Topology Matrix SchwartzMap
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.RealWeilRepresentation
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.WeilRepresentationPresentation
variable {n : ℕ} {α : ℝ} (h : α ≠ 0)
def μμ (x : ℝ) : ℂˣ := if 0 < x then 1 else Units.mk0 Complex.I Complex.I_ne_zero
def γγ (α : ℝ) (n : ℕ) : ℂˣ := (μμ (-1) / gg α 1) ^ n
def Good (x : E α n) : Prop := Uni (ω x) ∧ Continuous (ω x)
theorem Good.mul {x y : E α n} (a : Good x) (b : Good y) : Good (x * y) := by
  rw [Good, map_mul]; exact ⟨a.1.mul b.1, a.2.comp b.2⟩
variable {G : Subgroup (E α n)} (g1 : ∀ g, ∃ x ∈ G, pE x = g) (g2 : ∀ c, zE c ∈ G ↔ c = 1 ∨ c = -1)
  (g3 : ∀ a : GL (Fin n) ℝ, zE (μμ a.val.det) * eM a ∈ G) (g4 : ∀ b, eN b ∈ G) (g5 : zE (γγ α n) * eW h ∈ G)
end LocalHarmonicAnalysis.RealWeilRepresentation
end
end
