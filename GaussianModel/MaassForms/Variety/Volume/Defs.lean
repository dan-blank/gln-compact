import GaussianModel.MaassForms.Variety.Classes

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
variable (𝓕)

def volume (ξ : 𝓕.Cl) : ℝ := Classical.epsilon fun v => ∃ X, 𝓕.Rational X ∧ 𝓕.cls X = ξ ∧ 𝓕.HasVolume X v

end
end Maass.Varieties
