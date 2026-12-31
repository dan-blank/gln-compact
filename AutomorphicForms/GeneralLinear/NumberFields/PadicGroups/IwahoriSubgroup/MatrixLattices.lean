import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalZetaCoefficients
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FourierSupport

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.Arcs (Mv ft zl ordAt muAt intAt)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem q1 : 1 < q v := lt_of_lt_of_le one_lt_two (Arcs.LocalZetaIntegralTheory.q_two v)
theorem q0 : 0 < q v := one_pos.trans q1

end GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
