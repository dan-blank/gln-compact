import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.Foundations.Statement.Nullstellensatz.Constants
import GaussianModel.Foundations.Galois.Defs

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Filter Topology MeasureTheory
variable {K F E : Lin} [Tensor K] [Tensor F] [Tensor E]

structure Over (K : Lin) [Tensor K] where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [rich : IsRich Ω]
  j : SitedFieldEmbedding K Ω

attribute [instance] Over.tensor Over.complete Over.rich

end Maass.Remote
