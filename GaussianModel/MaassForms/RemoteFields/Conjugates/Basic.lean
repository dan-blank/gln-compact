import GaussianModel.MaassForms.RemoteFields.Conjugates.Defs
import GaussianModel.MaassForms.RichFields.RichSubfields
import GaussianModel.Foundations.Nullstellensatz.Constants.BaseConstants
import GaussianModel.Foundations.Statement.Nullstellensatz.Hensel

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Constants
variable {K F E Ω : Lin} [Tensor K] [Tensor F] [Tensor E] [Tensor Ω] {f : SitedFieldEmbedding K F}

variable [Complete K] [Complete F] [Complete E] [Complete Ω]

theorem isRich_of_isClosure {k N : SubField Ω} (h : IsClosure k N) (r : k.Rich) : IsRich N.lin := (h.1.rich_of_intermediate r h.1.le le_rfl).isRich_lin

theorem isClosure_lin {k N : SubField Ω} (h : IsClosure k N) (r : k.Rich) : IsClosure (⊤ : SubField N.lin) ⊤ :=
  .of_image (j := N.incl) (by rw [← SitedFieldEmbedding.range, N.range_incl]; exact h.self r) (isRich_of_isClosure h r).out

theorem separablyClosed (h : IsClosure (⊤ : SubField K) ⊤) : SeparablyClosed K :=
  fun M g _ _ _ => M.j.range_apply.1 (h.2 _ M.j ⊤ g.top trivial)

variable [IsRich E]

end Maass.Remote
