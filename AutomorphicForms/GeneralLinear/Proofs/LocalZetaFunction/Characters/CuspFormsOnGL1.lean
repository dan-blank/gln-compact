import AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetEquation
import AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.CircleHomomorphisms
import AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.CuspFormsOnGL1
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co (blockScalar_mul)

variable {k : Type} [Field k] [NumberField k]

section pure
variable {R : Type} [CommRing R]

theorem scalar_det_eq_self_GL1 (y : GL (Fin 1) R) : blockScalarDiagonal 1 (GeneralLinearGroup.det y) = y := by
  refine Units.ext ?_
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  show (Matrix.diagonal fun a : Fin 1 => if a.val < 1 then ((GeneralLinearGroup.det y : Rˣ) : R) else 1) 0 0 = y.val 0 0
  rw [Matrix.diagonal_apply_eq, if_pos (by simp)]
  show Matrix.det y.val = _
  rw [Matrix.det_fin_one]

theorem det_scalar_eq_self_GL1 (z : Rˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 z : GL (Fin 1) R) = z := by
  refine Units.ext ?_
  show Matrix.det (Matrix.diagonal fun a : Fin 1 => if a.val < 1 then (z : R) else 1) = z
  rw [Matrix.det_fin_one, Matrix.diagonal_apply_eq, if_pos (by simp)]

theorem comm1 (x y : GL (Fin 1) R) : x * y = y * x := by
  rw [← scalar_det_eq_self_GL1 x, ← scalar_det_eq_self_GL1 y, ← blockScalar_mul, ← blockScalar_mul, mul_comm]

theorem dia_one_one_eq_one {n : ℕ} : (blockScalarDiagonal 1 (1 : Rˣ) : GL (Fin n) R) = 1 := by
  refine Units.ext ?_
  show Matrix.diagonal _ = 1
  rw [← Matrix.diagonal_one]; congr 1; funext a; simp
end pure

theorem le_one_of_pow {a b C : ℝ} (b0 : 0 < b) (h : ∀ m : ℕ, a ^ m * b ≤ C) : a ≤ 1 := by
  by_contra h1
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / b) (not_le.1 h1)
  rw [div_lt_iff₀ b0] at hm
  exact absurd (h m) (not_le.2 hm)

end GeneralLinearForms.Proofs₂.CuspFormsOnGL1
