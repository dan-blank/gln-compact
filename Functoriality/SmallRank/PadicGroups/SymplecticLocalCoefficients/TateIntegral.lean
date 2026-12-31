import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.Statement
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {χ : Fv F v → ℂ} {ψ : AddChar (Fv F v) Circle} {ρ τ : Rp (GLv (Fin 1) v)}
def Ch (ρ : Rp (GLv (Fin 1) v)) (χ : Fv F v → ℂ) : Prop := (∃ y : ρ.Y, y ≠ 0) ∧ ∀ g y, ρ.π g y = χ g.val.det • y
theorem Ch.dual (h : Ch ρ χ) {χ'} (h' : Ch τ χ') (d : IsDual τ ρ) : Ch τ fun x => (χ x)⁻¹ := by
  obtain ⟨B, b0, b⟩ := d
  refine ⟨h'.1, fun g y => (h'.2 g y).trans (congrArg (· • y) (eq_inv_of_mul_eq_one_left (by_contra fun n => b0 ?_)))⟩
  ext y y'
  have := b g y y'
  simp only [h.2, h'.2, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 (show (χ' g.val.det * χ g.val.det - 1) * B y y' = 0 by linear_combination this)).resolve_left
    (sub_ne_zero.2 n)
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {χ : Fv F v → ℂ} {ψ : AddChar (Fv F v) Circle} {ρ τ : Rp (GLv (Fin 1) v)}
open LocalHarmonicAnalysis.MirabolicRankinSelberg
theorem cpow_q (a : ℤ) (s : ℂ) : ((qv v ^ a : ℝ) : ℂ) ^ s = Xs v s ^ (-a) := by
  rw [Xs, ← Complex.cpow_int_mul, ← Real.rpow_intCast, Complex.ofReal_cpow (residueCard_pos₃ v).le,
    ← Complex.cpow_mul _ (by simp [← Complex.ofReal_log (residueCard_pos₃ v).le, Real.pi_pos])
      (by simp [← Complex.ofReal_log (residueCard_pos₃ v).le, Real.pi_pos.le])]
  congr 1; push_cast; ring
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
