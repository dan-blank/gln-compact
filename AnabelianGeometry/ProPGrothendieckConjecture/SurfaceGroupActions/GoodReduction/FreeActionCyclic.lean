import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.ActionFromComponents
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.InertiaGenerators
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
theorem continuous_padicInt_toZModPow (p : ℕ) [Fact p.Prime] (E : ℕ) : Continuous (PadicInt.toZModPow (p := p) E) := by
  rw [continuous_discrete_rng]
  intro c
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨Metric.closedBall x ((p : ℝ) ^ (-E : ℤ)), fun y hy => ?_, IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne',
    Metric.mem_closedBall_self (by positivity)⟩
  have : y - x ∈ RingHom.ker (PadicInt.toZModPow (p := p) E) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    simpa [dist_eq_norm] using hy
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  exact this.trans hx
theorem exists_locallyConstant_character_pow_eq_one {p : ℕ} [Fact p.Prime] {G k : Type} [Group G] [TopologicalSpace G] [Field k] [CharZero k] [IsAlgClosed k] (l : G →* Multiplicative ℤ_[p]) (hl : Continuous l) (n : ℕ) :
    ∃ χ : G →* kˣ, IsLocallyConstant χ ∧ (∀ d, χ d ^ p ^ n = 1) ∧ ∀ d (c : ℤ), χ d ^ c = 1 → PadicInt.toZModPow n ((c : ℤ_[p]) * (l d).toAdd) = 0 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (p ^ n)
  have h1 := hζ.isUnit_unit (NeZero.ne _)
  let ψ := AddChar.zmodChar (p ^ n) h1.pow_eq_one
  refine ⟨ψ.toMonoidHom.comp ((AddMonoidHom.toMultiplicative (PadicInt.toZModPow n).toAddMonoidHom).comp l), ?_, fun d => ?_, fun d c h => ?_⟩
  · have : IsLocallyConstant fun d => PadicInt.toZModPow n (l d).toAdd :=
      (IsLocallyConstant.iff_continuous _).2 ((continuous_padicInt_toZModPow p n).comp (continuous_toAdd.comp hl))
    exact this.comp ψ
  · change ψ (PadicInt.toZModPow n (l d).toAdd) ^ _ = 1
    rw [AddChar.zmodChar_apply, ← pow_mul, mul_comm, pow_mul, h1.pow_eq_one, one_pow]
  · change ψ (PadicInt.toZModPow n (l d).toAdd) ^ c = 1 at h
    rw [← AddChar.map_zsmul_eq_zpow, AddChar.zmodChar_apply, h1.pow_eq_one_iff_dvd] at h
    rw [map_mul, map_intCast, ← zsmul_eq_mul, ← ZMod.val_eq_zero]
    exact Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
end ProPGrothendieck.CurveFamilyReduction
