import AnabelianGeometry.Foundations.LFunctions.EulerProducts.Defs

namespace PadicSections
namespace G
namespace EulerProductSplitting

open PowerSeries PadicSections.G.EulerProductSignedSet

variable {F : Type} [Field F]

theorem euler_neg (n : F →₀ ℤ) : euler (-n) = (euler n)⁻¹ := by
  unfold euler Finsupp.prod
  rw [Finsupp.support_neg, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  rw [Finsupp.neg_apply]
  show oneSubU b ^ (-(-n b)) = (oneSubU b ^ (-(n b)))⁻¹
  rw [neg_neg, zpow_neg, inv_inv]

end EulerProductSplitting
end G
end PadicSections
