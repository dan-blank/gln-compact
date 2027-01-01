import AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [MeasurableSpace K] {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
  {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ}

theorem bounded_by_size (g : GL (Fin n) K) : HasEntriesBoundedBy (sz g) g := by
  intro a b
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖))
      (fun a _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun b _ => by positivity) (Finset.mem_univ b)
  have h2 := norm_nonneg (g.val a b)
  have h3 := norm_nonneg (g.inv a b)
  unfold sz
  constructor <;> linarith

theorem one_le_sz (g : GL (Fin n) K) : 1 ≤ sz g := by
  unfold sz
  have : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  linarith

variable (Kp) in
def W (Ψ : Mx n K → ℂ) : Submodule ℂ (Kp n → ℂ) := Submodule.span ℂ {u | ∃ x, u = fun κ : Kp n => lt κ.1⁻¹ Ψ x}

end

end GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
