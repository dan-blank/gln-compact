import GaussianModel.MaassForms.Adelic.Arithmetic.Level
import GaussianModel.MaassForms.Adelic.Arithmetic.ProjectiveLine

noncomputable section
namespace Maass.Adelic
open Filter Topology Matrix Set
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] {M M' B C p : ℕ}

theorem IsCls.inv {g : G ℓ} {r m} : IsCls g r m → IsCls g⁻¹ r.adjugate m.adjugate := by
  rintro ⟨x, a, rfl⟩
  have e : x.1.1.adjugate.det = x.1.1.det := by simp [det_adjugate]
  refine ⟨⟨.mk'' x.1.1.adjugate (e ▸ isUnits_det_units x.1), x.2.imp fun _ => .imp_right e.trans⟩, ?_,
    eq_inv_of_mul_eq_one_left ((cls_eq_cls (g := 1) (h := _ * x)).2 ⟨_, adjugate_mul x.1.1⟩).symm⟩
  simp [a, adjugate_fin_two, ← Matrix.ext_iff]

end Maass.Adelic
