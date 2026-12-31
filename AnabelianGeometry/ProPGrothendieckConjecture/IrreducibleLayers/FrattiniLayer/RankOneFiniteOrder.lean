import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries TrivSqZeroExt Matrix
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {I : Type}
def isFiniteOrderPoint (e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) : Prop := Continuous e ∧ ∃ n : ℕ, ∀ i, (1 + e (X i)) ^ p ^ n = 1
theorem padicInt_to_padicComplex_injective : Function.Injective (zC p) := (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).injective
theorem eq_zero_of_finiteOrderPoint_vanishing [Finite I] {f : MvPowerSeries I ℤ_[p]} (h : ∀ e, isFiniteOrderPoint e → e f = 0) : f = 0 := MvPowerSeries.ext fun d => by
  have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => f) (fun _ => 1) (fun e c t => by rw [Fintype.sum_unique, h e ⟨c, t⟩, mul_zero]) d
  rwa [Fintype.sum_unique, one_mul, ← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at this
theorem continuous_ringHom_apply_C {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (a : ℤ_[p]) : e (C a) = zC p a :=
  congrFun (PadicInt.denseRange_intCast.equalizer (g := e ∘ C) (c.comp WithPiTopology.continuous_C) continuous_padicInt_to_padicComplex₂ (funext fun n => by simp)) a
theorem onePlusXMulPderiv_mul (i : I) (f g : MvPowerSeries I ℤ_[p]) : onePlusXMulPderiv i (f * g) = f * onePlusXMulPderiv i g + g * onePlusXMulPderiv i f := by
  simp only [onePlusXMulPderiv, Derivation.leibniz, smul_eq_mul]; ring
theorem continuous_onePlusXMulPderiv (i : I) : Continuous (onePlusXMulPderiv (p := p) i) := continuous_const.mul (continuous_pi fun d =>
  Continuous.congr ((WithPiTopology.continuous_coeff _ (d + .single i 1)).mul continuous_const) fun f => (coeff_pderiv f d).symm)
theorem onePlusXMulPderiv_chain_rule [Fintype I] {σ : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℤ_[p]} (c : Continuous σ) (i : I) (a : I → MvPowerSeries I ℤ_[p]) (h : ∀ j, onePlusXMulPderiv i (σ (1 + X j)) = a j * σ (1 + X j)) (f) :
    onePlusXMulPderiv i (σ f) = ∑ j, a j * σ (onePlusXMulPderiv j f) := by
  classical
  let e : MvPowerSeries I ℤ_[p] →+* DualNumber (MvPowerSeries I ℤ_[p]) :=
    { toFun := fun f => inl (σ f) + inr (onePlusXMulPderiv i (σ f) - ∑ j, a j * σ (onePlusXMulPderiv j f))
      map_one' := by ext1 <;> simp [onePlusXMulPderiv]
      map_zero' := by ext1 <;> simp [onePlusXMulPderiv]
      map_add' := fun f g => by
        ext1
        · simp
        · simp [onePlusXMulPderiv, mul_add, Finset.sum_add_distrib]; ring
      map_mul' := fun f g => by
        ext1
        · simp
        · simp only [onePlusXMulPderiv_mul, map_add, map_mul, DualNumber.snd_mul, snd_add, fst_add, fst_inl, snd_inl, fst_inr, snd_inr, add_zero, zero_add,
            mul_add, Finset.sum_add_distrib, mul_left_comm (a _), ← Finset.mul_sum]
          ring }
  have ce : Continuous e := (TrivSqZeroExt.continuous_inl.comp c).add (TrivSqZeroExt.continuous_inr.comp (((continuous_onePlusXMulPderiv i).comp c).sub
    (continuous_finsetSum _ fun j _ => continuous_const.mul (c.comp (continuous_onePlusXMulPderiv j)))))
  have := continuous_eval_mvPowerSeries_ext ce (e' := (inlHom _ _).comp σ) (TrivSqZeroExt.continuous_inl.comp c) fun j => by
    ext1
    · simp [e]
    · simpa [e, onePlusXMulPderiv, pderiv_X, Pi.single_apply, apply_ite, sub_eq_zero] using h j
  simpa [e, sub_eq_zero] using congrArg snd (DFunLike.congr_fun this f)
end ProPGrothendieck.IR
