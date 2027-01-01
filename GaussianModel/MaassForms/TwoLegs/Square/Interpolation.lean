import GaussianModel.MaassForms.TwoLegs.Square.Kernels

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {α : Type*} {δ ε r : ℝ} {K S X : L.Sub Unit} {R : Set Site}

variable {N : Cover Θ Z}

instance instNeBotCarrierComapRealPosAtTop_gaussianModel : (comap Z.pos atTop).NeBot := NeBot.comap_of_surj inferInstance fun t => ⟨_, Z.pos_real t⟩

variable [HasCopies L]

end Maass.Legs.Square
