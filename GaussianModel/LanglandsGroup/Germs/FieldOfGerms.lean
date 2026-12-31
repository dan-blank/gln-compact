import GaussianModel.LanglandsGroup.Germs.Statement
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers.GroupSurjective
import GaussianModel.SteinbergRankThree.ConstantExtension.Covers.GroupSurjective

namespace LanglandsGroupTheory.Germs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology SteinbergRankThree.Constants.Small
open SteinbergRankThree (SmallField)
open Statement (AreGerms)

variable {L k K Ω : Lin} [World L] [Tensor k] [Tensor K] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {𝔽 : SmallField N}
  {A : ℝ → L.Sub Unit} (mem : ∀ t, 𝔽.field (A t)) (act : ∀ z t, N.act z (A t) = A (t + Z.pos z))

theorem tendsto_real : Tendsto Z.real atTop (cocompact Z) := Z.isometry_real.isClosedEmbedding.tendsto_cocompact.mono_left atTop_le_cocompact

variable [Complete k] [IsRich k] [Complete K] (𝓔 : Enlargement 𝔽 k K)

end LanglandsGroupTheory.Germs
