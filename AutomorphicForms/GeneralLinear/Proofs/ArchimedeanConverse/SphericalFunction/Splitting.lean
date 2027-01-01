import AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteFunctionalEquation
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist
import AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckePolynomials
import AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights
import AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalFunctionSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cj (A : AdeleComponentProperties k) (v : Pl k) : Continuous (finitePlaceEmbedding v : _ → G k n) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin n) (Fin n) (v.adicCompletion k) => (1 + (g - 1).map (ev v) : Matrix (Fin n) (Fin n) (Ad k))
  exact continuous_const.fun_add ((continuous_id.fun_sub continuous_const).matrix_map (A.cont.2.2 v).2))

def red (u u' : Pl k) (g : G k n) : G k n := g * finitePlaceEmbedding u (gv u g)⁻¹ * finitePlaceEmbedding u' (gv u' g)⁻¹

variable {u u' : Pl k}

end GeneralLinearForms.Proofs₂.SphericalFunctionSplitting
