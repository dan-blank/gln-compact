import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryWeightTwo
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.OpenLevelForms
open AutomorphicRepresentationsGL (ev ev_cont IntegralFiniteAdeles₃)

section cut
variable {A : Type} [CommRing A]

theorem cut_aux {e : A} (he : e * e = e) {a b : Matrix (Fin 2) (Fin 2) A} (h : a * b = 1) :
    (1 + e • (a - 1)) * (1 + e • (b - 1)) = 1 := by
  have h2 : (a - 1) * (b - 1) = -(a - 1) - (b - 1) := by
    have : (a - 1) * (b - 1) = a * b - a - b + 1 := by noncomm_ring
    rw [this, h]; abel
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, he, h2]
  module

def cut (e : A) (he : e * e = e) (k : GL (Fin 2) A) : GL (Fin 2) A :=
  ⟨1 + e • (k.val - 1), 1 + e • (k⁻¹.val - 1), cut_aux he (by simp), cut_aux he (by simp)⟩

end cut

variable {F : Type} [Field F] [NumberField F]

end TotallyRealModularity.OpenLevelForms
