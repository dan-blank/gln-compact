import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.MatrixLattices

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.Arcs (Mv ft zl ordAt muAt intAt)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

def wt (X : ℂ) (x : AdicGeneralLinear v n) : ℂ := X ^ ordAt x.val.det * (‖x.val.det‖ ^ (((n : ℝ) - 1) / 2) : ℝ)
variable (v n) in
def Small (X : ℂ) : Prop := X ≠ 0 ∧ ‖X‖ * q v ^ n ≤ 1
variable {X : ℂ} {E E' : Fin n → Fin n → ℝ} {F : AdicGeneralLinear v n → ℂ}

theorem small : ∀ᶠ X in 𝓝[≠] 0, Small n v X := eventually_mem_nhdsWithin.and <| mem_nhdsWithin_of_mem_nhds <|
  ((continuous_norm.mul continuous_const).continuousAt.eventually_lt continuousAt_const (by simp)).mono fun _ h => le_of_lt h

theorem wt_eq {x : AdicGeneralLinear v n} {j : ℤ} (h : ‖x.val.det‖ = q v ^ (-j)) : wt X x = (X * ((q v)⁻¹ ^ (((n : ℝ) - 1) / 2) : ℝ)) ^ j := by
  rw [wt, (Arcs.LocalZetaIntegralTheory.ord_iff' (Arcs.LocalZetaIntegralTheory.det_ne x) j).2 h, h, mul_zpow, ← Complex.ofReal_zpow, ← _root_.inv_zpow', ← Real.rpow_intCast, ← Real.rpow_intCast,
    ← Real.rpow_mul (inv_pos.2 q0).le, ← Real.rpow_mul (inv_pos.2 q0).le, mul_comm (j : ℝ)]

theorem wt_one {x : AdicGeneralLinear v n} (h : ‖x.val.det‖ = 1) : wt X x = 1 := by rw [wt_eq (j := 0) (by simpa using h), zpow_zero]

variable (H : Arcs.St_haar k)
include H

variable (hn : 0 < n)
include hn

end GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
