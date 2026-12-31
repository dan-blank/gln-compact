import GaussianModel.SteinbergRankThree.Frobenius.Lattices.GaussPoints
import GaussianModel.SteinbergRankThree.Frobenius.Lattices.Reduction
import GaussianModel.RankTwo.Foundations.SampledSystems.Product
import GaussianModel.SteinbergRankThree.Frobenius.Lattices.RoofTransfer
import GaussianModel.SteinbergRankThree.Frobenius.Lattices.Langton

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x)

def inertia : Subgroup x.unif.group where
  carrier := {g | (∀ A : 𝓕.Fn.Sub Unit, red (η.embAt g A) = red (η.emb A)) ∧ ∀ X : η.Metric, (g • X).weight = x.unif.scale g * X.weight}
  one_mem' := by simp [η.embAt_apply, Action.one_apply]
  mul_mem' a b := ⟨fun A => by rw [η.embAt_comp, a.1]; exact b.1 A, fun X => by rw [mul_smul, a.2, b.2, map_mul, mul_assoc]⟩
  inv_mem' {g} a := ⟨fun A => by rw [η.embAt_apply, ← a.1, ← η.embAt_comp]; simp [η.embAt_apply, Action.one_apply], fun X => by
    conv_rhs => rw [← smul_inv_smul g X, a.2, ← mul_assoc, ← map_mul, inv_mul_cancel, _root_.map_one, one_mul]⟩

variable {η}

variable (h : ∀ A : 𝓕.Fn.Sub Unit, red (η.emb (𝓕.act x.S A)) = red (η.emb A))
include h

end
end SteinbergRankThree.Frobenius.Radius
