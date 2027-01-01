import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Defs
import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.UltrametricMatrices
import AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.OpenStabilisers

open NumberField IsDedekindDomain RamanujanSelberg Matrix Polynomial IsUltrametricDist

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
namespace IwahoriMatrixBounds
open GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem hq : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
theorem q0 : 0 < q v := one_pos.trans hq
instance ultra : IsUltrametricDist (v.adicCompletion k) := isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((adelic_analysis_basis_statement k).nrm v x).2.2 y).2
theorem nrm {x : v.adicCompletion k} (h : x ≠ 0) : ∃ j : ℤ, ‖x‖ = q v ^ (-j) :=
  ⟨-WithZero.log (Valued.v x), (((adelic_analysis_basis_statement k).nrm v x).2.1 _).1 (by rw [neg_neg, WithZero.exp_log (by simpa using h)])⟩
theorem nrm_unif {ϖ} (h : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by simpa using (((adelic_analysis_basis_statement k).nrm v ϖ.val).2.1 1).1 h
theorem nrm_lt {x : v.adicCompletion k} (h : ‖x‖ < 1) : ‖x‖ ≤ (q v)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simpa using q0.le
  obtain ⟨j, hj⟩ := nrm h0
  rw [hj, zpow_lt_one_iff_right₀ hq] at h
  rw [hj, ← _root_.zpow_neg_one]; exact zpow_le_zpow_right₀ hq.le (by omega)

variable (v n) in
def T (j : ℤ) : ℝ := q v ^ (-(j : ℝ) / n)
variable (hn : 1 ≤ n)
include hn
end IwahoriMatrixBounds

end GeneralLinearForms.JacquetLanglandsSteinberg
