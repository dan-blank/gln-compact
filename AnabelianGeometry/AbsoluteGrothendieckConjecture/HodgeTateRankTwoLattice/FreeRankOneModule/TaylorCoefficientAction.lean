import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Cocycle
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.GaloisData
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NonCyclotomicExample.Module
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main

noncomputable section

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

section Mat

variable {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))

theorem congruenceLevelSet_single_le (i : Fin h) (k : Fin h) : ‖(Pi.single i 1 : padicRationalSpace p h) k‖ ≤ 1 := by
  rw [Pi.single_apply]
  split_ifs <;> simp

variable {act}

theorem congruenceLevelSet_inj : Function.Injective (PadicInt.Coe.ringHom (p := p)) :=
  fun _ _ hxy => PadicInt.ext hxy

theorem congruenceLevelSet_dvd_iff (n : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ n ∣ x ↔ PadicInt.toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem congruenceLevelSet_iff (n : ℕ) (M : Matrix (Fin h) (Fin h) ℤ_[p]) :
    (∀ i j, (p : ℤ_[p]) ^ n ∣ M i j - if i = j then 1 else 0) ↔
      M.map (PadicInt.toZModPow n) = 1 := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [congruenceLevelSet_dvd_iff, Matrix.map_apply, Matrix.one_apply, map_sub, sub_eq_zero]
  split_ifs <;> simp

end Mat

theorem congruenceLevelSet_smul_tsum {β : Type*} (σ : padicInertiaSubgroup p) (f : β → ℂ_[p]) :
    σ • ∑' b, f b = ∑' b, σ • f b := by
  show galoisExtendCompletion (σ : padicAbsGaloisGroup p) (∑' b, f b) = ∑' b, galoisExtendCompletion (σ : padicAbsGaloisGroup p) (f b)
  by_cases hf : Summable f
  · exact hf.map_tsum (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) (galoisExtendCompletion_continuous _)
  · have hg : ¬ Summable (fun b => galoisExtendCompletion (σ : padicAbsGaloisGroup p) (f b)) := by
      intro hs
      apply hf
      have := hs.map (galoisExtendCompletion ((σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) (galoisExtendCompletion_continuous _)
      convert this using 1
      funext b
      show f b = (σ⁻¹ : padicInertiaSubgroup p) • (σ • f b)
      exact (inv_smul_smul σ (f b)).symm
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hg, map_zero]

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
